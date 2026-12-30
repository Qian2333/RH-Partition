import Lib.PadicHodge.Crystalline.FixedRatios
import Lib.PadicHodge.Crystalline.HodgeTateJumps

noncomputable section

namespace New.Period.crysCocycles

open Module TensorProduct

variable {p : ℕ} {Γ R R' T T' : Type*}
  {c : Γ → T} [ThePrime p] [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T']
  [Module R' T'] [Module ℤ_[p] T'] [IsScalarTower ℤ_[p] R' T'] [OverGp Γ p]
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}

lemma comp_mem (hc : c ∈ crysCocycles ρ) (f : T →ₗ[ℤ_[p]] T')
    (hf : ∀ (g : Γ) (x : T), f (ρ g x) = σ g (f x)) : f ∘ c ∈ crysCocycles σ := by sorry

lemma coboundary_mem (x : T) : (fun g : Γ ↦ ρ g x - x) ∈ crysCocycles ρ := by sorry

lemma apply_mul [Free ℤ_[p] T] (hc : c ∈ crysCocycles ρ) :
    ∀ g h : Γ, c (g * h) = c g + ρ g (c h) := by sorry

lemma mem_of_smul_mem {a : ℤ_[p]} (ha : a ≠ 0) : a • c ∈ crysCocycles ρ → c ∈ crysCocycles ρ := by sorry

end New.Period.crysCocycles

namespace New.Period

section CocycleContinuity

variable {p : ℕ} [ThePrime p]
  {Γ R T C : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup C] [Module R C] [Module ℤ_[p] C]
  [IsScalarTower ℤ_[p] R C] [OverGp Γ p] {ρ : Representation R Γ T}

open Algebra Submodule Matrix IsScalarTower Finset Function NonarchimedeanGroup algebraMap

lemma IsPotentiallyCrystalline.exists_hodge_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsPotentiallyCrystalline ρ) (e : Module.Basis ι ℤ_[p] T) :
    ∃ (k : ι → ℤ) (N : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR),

      HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) (univ.val.map k) ∧

      (∀ (g : Γ) (y : ι → BdR), N (coordAction ρ e g y) = toGp g • N y) ∧

      (∀ b : ι → BdR, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i : ι, b i ∈ hodgeFil (-k i)) ∧

      ∃ W : (Matrix ι ι BdRPlus)ˣ, ∀ g : Γ,
        (repMatrix ρ e g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k := by sorry

open Filter Module LinearMap PadicInt crysCocycles

variable (a : C →ₗ[R] crysCocycles ρ) [Free ℤ_[p] T]

@[local simp]
noncomputable def extensionRep : Representation R Γ (T × C) where
  toFun g := ((ρ g).coprod (proj g ∘ₗ (crysCocycles ρ).subtype ∘ₗ a)).prod (LinearMap.snd R T C)
  map_one' := by
    have h_one (c : C) : (a c : Γ → T) 1 = 0 := by simpa using apply_mul (a c).prop 1 1
    ext <;> simp [h_one]
  map_mul' g h := by ext <;> simp [apply_mul (a _).prop, add_comm]

lemma isAdmissible_extensionRep {F : Filter Γ} (h : IsAdmissible ρ F) :
    IsAdmissible (extensionRep a) F := by sorry

omit [Module ℤ_[p] C] [IsScalarTower ℤ_[p] R C] in

lemma jump_extensionRep_le [Module.Finite R T] {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {u : ℤ} (hu : u ≠ 0) :
    jump (extensionRep a) γ u ≤ jump ρ γ u := by sorry

lemma crysCocycles.eventually_eq_pow_smul [Module.Finite ℤ_[p] T] (h : IsPotentiallyCrystalline ρ)
    {c : Γ → T} (hc : c ∈ crysCocycles ρ) (m : ℕ) :
    ∀ᶠ g : Γ in nearOne Γ, ∃ y : T, c g = p ^ m • y := by sorry

end CocycleContinuity

section CocycleReduction

open Module Nat crysCocycles PadicInt LinearMap LE DiscreteModule Function AddSubgroup
  Topology
variable {p : ℕ} [ThePrime p]
  {Γ R T μ : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup μ] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] (hj : IsOpenEmbedding 𝒥.toGp)

variable (T) in

abbrev pPowMultiples (m : ℕ) : AddSubgroup T := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

@[simp]
lemma index_pPowMultiples (m : ℕ) : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T := by sorry

def zmodPowToUnits (m : ℕ) : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) :=
  (rootPowHom (PadicAlgCl p) (p ^ m)).val.comp
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ m}) (toZModPow m)
      (by simp [← ker_toZModPow])).toAddMonoidHom

lemma map_cyclotomicGp_smul [Module ℤ_[p] μ] (f : μ →+ DiscreteUnits (PadicAlgCl p)) {n : ℕ}
    (h : ∀ x : μ, p ^ n • f x = 0) (x : μ) (g : Gp p) :
    f ((cyclotomicGp g).val • x) = unitsRep g (f x) := by sorry

variable (h : IsPotentiallyCrystalline ρ) {S : Type} [CommRing S] {V : DiscreteModule S Γ}
  {q : T →+ V} {m : ℕ}

lemma nsmul_zmodPowToUnits (x : QuotSpan ((p : ℤ_[p]) ^ m)) : p ^ m • zmodPowToUnits m x = 0 := by sorry

include hj h

lemma crysCocycles.continuous_comp [TopologicalSpace μ] (q : T →+ μ) (hq : ∀ y : T, p ^ m • q y = 0)
    {x : Γ → T} (hx : x ∈ crysCocycles ρ) :
    Continuous (q ∘ x) := by sorry

variable (e : ∀ (g : Γ) (x : T), q (ρ g x) = V.ρ g (q x))
  (k : q.ker = pPowMultiples T m)

include e k in

lemma IsPotentiallyCrystalline.comp_mem_Z1 {c : Γ → T} (hc : c ∈ crysCocycles ρ) :
    q ∘ c ∈ Z1 V.ρ := by sorry

abbrev IsPotentiallyCrystalline.reducedCocycle : crysCocycles ρ →+ Z1 V.ρ :=
  AddMonoidHom.codRestrict ((q.compLeft Γ).domRestrict (crysCocycles ρ)) (Z1 V.ρ) fun ⟨_, hx⟩ ↦
    h.comp_mem_Z1 hj e k hx

lemma IsPotentiallyCrystalline.ker_reducedCocycle :
    (h.reducedCocycle hj e k).ker = pPowMultiples ↥(crysCocycles ρ) m := by sorry

lemma IsPotentiallyCrystalline.holdsCorestrictions
    (q_equivariant : ∀ (g : Γ) (x : T), q (ρ g x) = V.ρ g (q x))
    (q_ker : q.ker = pPowMultiples T m) [CompactSpace Γ] (q_surj : Surjective q)
    {U : OpenSubgroup Γ} (hU : IsOpenEmbedding (toGp.comp U.subtype)) :
    V.HoldsCorestrictions U
      (reducedCocycle (𝒥 := ⟨toGp.comp U.subtype, ⟨hU.isOpen_range⟩⟩) hU (h.comp U.subtype)
        (fun g : (U : Subgroup Γ) ↦ q_equivariant g) q_ker).range
      (h.reducedCocycle hj q_equivariant q_ker).range := by sorry

end CocycleReduction

end New.Period

section BlochKato
namespace New.Period

open Function Module IsScalarTower Submodule Multiset Bmax crysCocycles Algebra IsFractionRing
  LinearMap QuotientAddGroup NeZero algebraMap PadicInt Matrix
variable {p : ℕ} [ThePrime p]
  {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

lemma rank_comap_eq_add [IsDomain R] [Module R T'] {e : T →ₗ[R] T'} {N : Submodule R T'} :
    Module.rank R (N.comap e) = Module.rank R ↥(N ⊓ e.range) + Module.rank R e.ker := by sorry

lemma rank_eq_of_le_of_torsion [IsDomain R] [Module R T'] {A B : Submodule R T'} (hAB : A ≤ B)
    (h_tors : ∀ y ∈ B, ∃ t ≠ (0 : R), t • y ∈ A) :
    Module.rank R A = Module.rank R B := by sorry

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in

lemma exists_pow_mul_coboundary_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {c : Γ → ι → ℚ_[p]}
    (hc : ∀ (g : Γ) (i : ι), (c g i : BdRPlus) = coboundaryMap (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ‖(p : ℚ_[p]) ^ s * c g i‖ ≤ 1 := by sorry

lemma crysCocycles.finite_and_finrank_eq_of_rank_eq {n : ℕ}
    (h_rank : Module.rank ℤ_[p] (crysCocycles ρ) = n) :
    Module.Finite ℤ_[p] (crysCocycles ρ) ∧ finrank ℤ_[p] (crysCocycles ρ) = n := by sorry

lemma frobEnd_algebraMap_padicInt (a : ℤ_[p]) :
    frobEnd (algebraMap ℤ_[p] Bmax a) = algebraMap ℤ_[p] Bmax a := by sorry

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in

lemma exists_padicInt_eq_pow_smul_of_frobEnd_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : Basis ι ℤ_[p] T} {x : ι → BdRPlus} {Dy : Γ → ι → Bmax}
    (h_fixed : ∀ (g : Γ) (i : ι), frobEnd (Dy g i) = Dy g i)
    (h_coboundary : ∀ (g : Γ) (i : ι), (Dy g i : BdR) = coboundaryMap (coordAction ρ ε) x g i) :
    ∃ s : ℕ, ∀ (g : Γ) (i : ι), ∃ t : ℤ_[p], (t : Bmax) = (p : ℤ_[p]) ^ s • Dy g i := by sorry

omit [Free ℤ_[p] T] [Module.Finite ℤ_[p] T] in

lemma rank_comap_coboundary_eq {ι : Type} [Fintype ι] [DecidableEq ι] (ε : Basis ι ℤ_[p] T) :
    let D : (ι → Bmax) →ₗ[ℤ_[p]] Γ → ι → Bmax := coboundaryMap (coordAction (B := Bmax) ρ ε)
    let incl : (Γ → T) →ₗ[ℤ_[p]] Γ → ι → Bmax :=
      ((Algebra.linearMap ℤ_[p] Bmax).compLeft ι ∘ₗ ε.equivFun.toLinearMap).compLeft Γ
    Module.rank ℤ_[p] (incl.range.comap D) =
      Module.rank ℤ_[p] (crysCocycles ρ) + Module.rank ℤ_[p] D.ker := by sorry

lemma rank_comap_frob_sub_prod_eq {ι : Type} [Fintype ι] [DecidableEq ι] {k : ι → ℤ}
    {N : (ι → BdR) ≃ₗ[ℤ_[p]] ι → BdR}
    (hP : ∀ b : ι → BdR, (∃ x : ι → BdRPlus, N ((↑) ∘ x) = b) ↔ ∀ i : ι, b i ∈ hodgeFil (-k i))
    (Z : Submodule ℤ_[p] (ι → Bmax)) :
    let P : Submodule ℤ_[p] (ι → BdR) :=
      (N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] BdRPlus BdR).toLinearMap.compLeft ι).range
    let u : (ι → Bmax) →ₗ[ℤ_[p]] ι → BdR :=
      N.toLinearMap ∘ₗ (toAlgHom ℤ_[p] Bmax BdR).toLinearMap.compLeft ι
    let w : (ι → localFieldOf Γ) →ₗ[ℤ_[p]] ι → BdR :=
      ((toAlgHom ℤ_[p] (PadicAlgCl p) BdR).comp
        ((localFieldOf Γ).val.restrictScalars ℤ_[p])).toLinearMap.compLeft ι
    let Φ : (ι → Bmax) →ₗ[ℤ_[p]] (ι → Bmax) × ((ι → BdR) ⧸ P) :=
      (actionRep ℤ_[p] (ι → Bmax) (.id FrobGal) ⟨.ofAdd 1, 1⟩ - 1).prod (P.mkQ ∘ₗ u)
    Module.rank ℤ_[p] ((Z.prod (P.mkQ ∘ₗ w).range).comap Φ) =
      Module.rank ℤ_[p] Z + Module.rank ℤ_[p] ({i // k i < 0} → localFieldOf Γ) +
        Module.rank ℤ_[p] (ι → ℚ_[p]) := by sorry

lemma crysCocycles.finrank_eq (h : IsPotentiallyCrystalline ρ) {J : Multiset ℤ}
    (hJ : HasJumps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) J) :
    Module.Finite ℤ_[p] (crysCocycles ρ) ∧
      finrank ℤ_[p] (crysCocycles ρ) = finrank ℤ_[p] T + 𝒥.toGp.range.index * J.countP (· < 0) := by sorry

lemma crysCocycles.fg (h : IsPotentiallyCrystalline ρ) : Module.Finite R (crysCocycles ρ) := by sorry

lemma IsPotentiallyCrystalline.exists_coboundary_eq_smul (h : IsPotentiallyCrystalline ρ)
    (h_pos : ∀ u : ℤ, jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → 0 < u) {c : Γ → T}
    (hc : c ∈ crysCocycles ρ) :
    ∃ t ≠ (0 : ℤ_[p]), ∃ x : T, (fun g : Γ ↦ ρ g x - x) = t • c := by sorry

lemma crysCocycles.apply_eq_zero_of_cyclotomicGp {a : ℕ}
    (h_twist : ∀ (g : Γ) (x : T), ρ g x = (χ g ^ (-a : ℤ)).val • x) {c : Γ → T}
    (hc : c ∈ crysCocycles ρ) {s : Γ} (hρs : ρ s = 1)
    (hs_mem_inertia : a = 0 → IsWeilPair (toGp s) 0) :
    c s = 0 := by sorry

end New.Period

end BlochKato

end
