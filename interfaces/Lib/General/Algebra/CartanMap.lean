import Lib.ClassField.GaloisCohomology.ContinuousCocycles

namespace New.DiscreteModule

open MulAction Equiv QuotientGroup Finset Finite Submonoid Function commutatorElement Subgroup
  Module.End Fintype

attribute [local instance low] Fintype.ofFinite

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

def IsHigmanProjective (Q : Subgroup G) [Finite (G ⧸ Q)] (A : DiscreteModule R G) : Prop :=
  ∃ τ : A →+ A, ∀ a : A.V, ∑ g : G ⧸ Q, A.ρ g.out (τ (A.ρ g.out⁻¹ a)) = a

abbrev TrivialOn (Q : Subgroup G) (A : DiscreteModule R G) : Prop := ∀ g ∈ Q, ∀ m : A.V, A.ρ g m = m

lemma TrivialOn.conj_apply_eq_of_mk_eq {Q : Subgroup G} {A : DiscreteModule R G}
    (hA : A.TrivialOn Q) (τ : A →+ A) {g g' : G} (h_coset : (g : G ⧸ Q) = (g' : G ⧸ Q)) (a : A.V) :
    A.ρ g (τ (A.ρ g⁻¹ a)) = A.ρ g' (τ (A.ρ g'⁻¹ a)) := by sorry

lemma TrivialOn.isHigmanProjective_iff {Q : Subgroup G} [Finite (G ⧸ Q)] {A : DiscreteModule R G}
    (hA : A.TrivialOn Q) (s : G ⧸ Q → G) (hs : ∀ x : G ⧸ Q, (s x : G ⧸ Q) = x) :
    A.IsHigmanProjective Q ↔
      ∃ τ : A →+ A, ∀ a : A.V, ∑ x : G ⧸ Q, A.ρ (s x) (τ (A.ρ (s x)⁻¹ a)) = a := by sorry

abbrev permModule (A : DiscreteModule R G) {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    [DiscreteTopology Δ] (Y : Type) [Finite Y] [MulAction Δ Y] : DiscreteModule R (G × Δ) :=
  of (V := Y → A)
    { toFun g := LinearMap.pi fun x : Y ↦ A.ρ g.1 ∘ₗ LinearMap.proj (g.2⁻¹ • x)
      map_one' := by aesop
      map_mul' := by aesop (add simp mul_smul) }

structure FiniteKilledFixedInj (n : ℕ) (Q : Subgroup G) (z : G) (m : ℕ) (A : DiscreteModule R G) :
    Prop where

  finite : Finite A

  nsmul_eq_zero : ∀ a : A, n • a = 0

  trivialOn : A.TrivialOn Q

  injective : Injective ⇑(A.ρ z - m)

section FiniteKilledFixedInj
variable {n : ℕ} {Q : Subgroup G} {z : G} {m : ℕ}

lemma FiniteKilledFixedInj.left_of_isShortExact {A B M : DiscreteModule R G} {ι : A.Hom B}
    {π : B.Hom M} (h_exact : IsShortExact ι π) (hB : B.FiniteKilledFixedInj n Q z m) :
    A.FiniteKilledFixedInj n Q z m := by sorry

lemma FiniteKilledFixedInj.right_of_isShortExact {A B M : DiscreteModule R G} {ι : A.Hom B}
    {π : B.Hom M} (h_exact : IsShortExact ι π) (hB : B.FiniteKilledFixedInj n Q z m) :
    M.FiniteKilledFixedInj n Q z m := by sorry

end FiniteKilledFixedInj

lemma isHigmanProjective_of_coprime_index {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {A : DiscreteModule R G} (h_killed : ∀ a : A, n • a = 0) (h_coprime : n.Coprime Q.index) :
    A.IsHigmanProjective Q := by sorry

lemma FiniteKilledFixedInj.isHigmanProjective_of_coprime {n : ℕ} {Q : Subgroup G} [Finite (G ⧸ Q)]
    {z : G} {m : ℕ} {A : DiscreteModule R G} (hA : A.FiniteKilledFixedInj n Q z m)
    (h_coprime : n.Coprime Q.index) : A.IsHigmanProjective Q := by sorry

@[elab_as_elim]
lemma devissage_induction {l n : ℕ} [hl : Fact l.Prime] {z : G} {m j : ℕ} (hn : l ^ j = n)
    (P Q : Subgroup G) [P.Normal]
    {p : ∀ A : DiscreteModule R G, FiniteKilledFixedInj n Q z m A → Prop}
    (h_pow : ∀ g ∈ P, ∃ i : ℕ, g ^ l ^ i ∈ Q)
    (h_base : ∀ (A : DiscreteModule R G) (hA : FiniteKilledFixedInj n Q z m A),
      FiniteKilledFixedInj l P z m A → p A hA)
    (h_ext : ∀ {A B C : DiscreteModule R G} {ι : Hom A B} {π : Hom B C}
      (h_exact : IsShortExact ι π) (hB : FiniteKilledFixedInj n Q z m B),
      p A (hB.left_of_isShortExact h_exact) → p C (hB.right_of_isShortExact h_exact) → p B hB) :
    ∀ (B : DiscreteModule R G) (hB : FiniteKilledFixedInj n Q z m B), p B hB := by sorry

lemma exists_open_sylow (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    [IsTopologicalGroup G] [CompactSpace G] :
    ∃ P : OpenSubgroup G,
      (U : Subgroup G) ≤ P ∧ l.Coprime P.toSubgroup.index ∧ ∀ g ∈ P, ∃ k : ℕ, g ^ l ^ k ∈ U := by sorry

abbrev diagonalPermModule [IsTopologicalGroup G] (A : DiscreteModule R G)
    (U : OpenNormalSubgroup G) (S : Subgroup (G ⧸ (U : Subgroup G))) [S.Normal] (Y : Type)
    [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y] : DiscreteModule R G :=
  letI : MulAction (G ⧸ (U : Subgroup G)) Y := compHom Y (mk' S)
  (A.permModule Y).restrictAlong ⟨(MonoidHom.id G).prod (mk' (U : Subgroup G)),
    Continuous.prodMk continuous_id continuous_mk⟩

lemma exists_normal_pow_mem_not_dvd_card (l : ℕ) [hl : Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (j : ℕ),
      S.Normal ∧ (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S ∧ ¬l ∣ Nat.card S := by sorry

lemma FiniteKilledFixedInj.diagonalPermModule [IsTopologicalGroup G] {l : ℕ} [hl : Fact l.Prime]
    {U : OpenNormalSubgroup G} {z : G} {A : DiscreteModule R G}
    (hA : A.FiniteKilledFixedInj l U z 1) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal] {j : ℕ}
    (hz_mem : (z : G ⧸ (U : Subgroup G)) ^ l ^ j ∈ S) (Y : Type) [Finite Y]
    [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y] :
    (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 := by sorry

open scoped Classical in

lemma isHigmanProjective_diagonalPermModule [IsTopologicalGroup G] [CompactSpace G] {l : ℕ}
    [Fact l.Prime] {U : OpenNormalSubgroup G} {A : DiscreteModule R G}
    (h_killed : ∀ x : A, l • x = 0) {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal]
    (hS_card : ¬l ∣ Nat.card S) {Y : Type} [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y]
    (a : Y → ZMod l) (h_sum : ∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) :
    (A.diagonalPermModule U S Y).IsHigmanProjective U := by sorry

variable (R) in
open scoped Classical in

lemma exists_diagonalPermModule_isHigmanProjective (l : ℕ) [Fact l.Prime] (U : OpenNormalSubgroup G)
    {z : G} [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U) :
    ∃ (S : Subgroup (G ⧸ (U : Subgroup G))) (_hS : S.Normal),
      ∀ {A : DiscreteModule R G}, A.FiniteKilledFixedInj l U z 1 →
      ∀ (Y : Type) [Finite Y] [MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) Y],
        (A.diagonalPermModule U S Y).FiniteKilledFixedInj l U z 1 ∧
        ∀ a : Y → ZMod l, (∀ y : Y, ∑ g : (G ⧸ (U : Subgroup G)) ⧸ S, a (g⁻¹ • y) = 1) →
          (A.diagonalPermModule U S Y).IsHigmanProjective U := by sorry

abbrev orbitCompl (Δ : Type*) {Y : Type*} [Group Δ] [MulAction Δ Y] (y : Y) : SubMulAction Δ Y :=
  (SubMulAction.mk (orbit Δ y) fun g : Δ ↦ mem_orbit_of_mem_orbit g)ᶜ

lemma eq_one_of_prod_quotient.{u, v} (Δ : Type (max u v)) {X : Type u} [Group Δ] [Finite Δ]
    [Finite X] [MulAction Δ X] (f : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], ℚ≥0)
    (x : MulAction.fixedPoints Δ X)
    (h_empty : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y], IsEmpty Y → f Y = 1)
    (h_orbit : ∀ (Y : Type (max u v)) [Finite Y] [MulAction Δ Y] (y : Y),
      f Y = f (orbitCompl Δ y) * f (Δ ⧸ stabilizer Δ y))
    (h_prod : ∀ K : Subgroup Δ, f (X × Δ ⧸ K) = 1) :
    ∀ K : Subgroup Δ, f (Δ ⧸ K) = 1 := by sorry

lemma exists_isShortExact_permModule (A : DiscreteModule R G) {Γ Δ Y : Type} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Group Δ] [Finite Δ] [Finite Y] [MulAction Δ Y]
    (q : Γ →* Δ) (y : Y) :
    let C : SubMulAction Δ Y := orbitCompl Δ y
    let : MulAction Γ C := compHom C q
    let : MulAction Γ Y := compHom Y q
    let : MulAction Γ (Δ ⧸ stabilizer Δ y) := compHom (Δ ⧸ stabilizer Δ y) q
    ∃ (ι : (A.permModule (Δ := Γ) C).Hom (A.permModule Y))
      (π : (A.permModule (Δ := Γ) Y).Hom (A.permModule (Δ ⧸ stabilizer Δ y))),
      IsShortExact ι π := by sorry

lemma perm_pow_eq_one_of_map_sub {V : Type*} [AddCommGroup V] {n : ℕ}
    (h_killed : ∀ x : V, n • x = 0) {σ : Perm V} (hσ : ∀ x y : V, σ x - σ y = x - y) :
    σ ^ n = 1 := by sorry

def sumValuesHom (Δ M : Type) [Fintype Δ] [AddCommGroup M] : (Δ → M) →+ M :=
  .mk' (fun a : Δ → M ↦ ∑ g : Δ, a g) fun _ _ ↦ sum_add_distrib

abbrev hyperplaneAction {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (e : Δ → M) :
    MulAction Δ (sumValuesHom Δ M).ker where
  smul g x := ⟨fun d : Δ ↦ -e d + (e (g⁻¹ * d) + x.val (g⁻¹ * d)), by
    have h_sum (a : Δ → M) : ∑ d : Δ, a (g⁻¹ * d) = ∑ d : Δ, a d := sum_comp (.mulLeft g⁻¹) a
    simp [sumValuesHom, sum_add_distrib, h_sum, show ∑ d : Δ, x.val d = 0 from x.property]⟩
  one_smul x := Subtype.ext <| funext fun d ↦
    show -e d + (e (1⁻¹ * d) + x.val (1⁻¹ * d)) = x.val d by simp
  mul_smul g h x := Subtype.ext <| funext fun d ↦ by
    change -e d + (e ((g * h)⁻¹ * d) + x.val ((g * h)⁻¹ * d)) = -e d + (e (g⁻¹ * d) +
      (-e (g⁻¹ * d) + (e (h⁻¹ * (g⁻¹ * d)) + x.val (h⁻¹ * (g⁻¹ * d)))))
    simp [mul_assoc]

lemma hyperplaneAction_toPerm_apply {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (e : Δ → M)
    (g : Δ) (x : (sumValuesHom Δ M).ker) (d : Δ) :
    ((hyperplaneAction e).toPerm g x).val d = -e d + (e (g⁻¹ * d) + x.val (g⁻¹ * d)) := by sorry

lemma hyperplaneAction_toPerm_sub {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M] (e : Δ → M)
    (g : Δ) (x y : (sumValuesHom Δ M).ker) :
    (hyperplaneAction e).toPerm g x - (hyperplaneAction e).toPerm g y =
      (hyperplaneAction 0).toPerm g (x - y) := by sorry

lemma sum_hyperplaneAction_toPerm_apply_one {Δ M : Type} [Group Δ] [Fintype Δ] [AddCommGroup M]
    (e : Δ → M) (y : (sumValuesHom Δ M).ker) :
    ∑ g : Δ, (e 1 + ((hyperplaneAction e).toPerm g⁻¹ y).val 1) = ∑ g : Δ, e g := by sorry

def IsMultiplicative {n : ℕ} {Q : Subgroup G} {z : G} {m : ℕ}
    (φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj n Q z m → ℚ≥0) : Prop :=
  ∀ {A B D : DiscreteModule R G} {ι : A.Hom B} {π : B.Hom D} (h_exact : IsShortExact ι π)
    (hB : B.FiniteKilledFixedInj n Q z m),
    φ B hB = φ A (hB.left_of_isShortExact h_exact) * φ D (hB.right_of_isShortExact h_exact)

section Multiplicative
variable {l : ℕ} {U : OpenNormalSubgroup G} {z : G} [IsTopologicalGroup G] [CompactSpace G]
  {φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj l U z 1 → ℚ≥0}

lemma apply_eq_of_equiv (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {A B : DiscreteModule R G} {hA : A.FiniteKilledFixedInj l U z 1}
    {hB : B.FiniteKilledFixedInj l U z 1} (u : A.ρ.Equiv B.ρ) : φ A hA = φ B hB := by sorry

lemma apply_restrictAlong_eq_of_inv_mul_mem [Fact l.Prime] (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {H : Type} [Group H] [TopologicalSpace H] (P : Subgroup H) [P.Normal]
    (hP_pow : ∀ g ∈ P, g ^ l = 1) {s t : G →ₜ* H} (h_st : ∀ g : G, (t g)⁻¹ * s g ∈ P)
    (B : DiscreteModule R H) (hs : (B.restrictAlong s).FiniteKilledFixedInj l U z 1)
    (ht : (B.restrictAlong t).FiniteKilledFixedInj l U z 1) :
    φ (B.restrictAlong s) hs = φ (B.restrictAlong t) ht := by sorry

lemma apply_diagonalPermModule_eq_of_affine [Fact l.Prime] (h_mul : IsMultiplicative φ)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1)
    {S : Subgroup (G ⧸ (U : Subgroup G))} [S.Normal] {V : Type} [AddCommGroup V] [Finite V]
    (hV_killed : ∀ x : V, l • x = 0) {α β : MulAction ((G ⧸ (U : Subgroup G)) ⧸ S) V}
    (hα_sub : ∀ (δ : (G ⧸ (U : Subgroup G)) ⧸ S) (x y : V),
      α.toPerm δ x - α.toPerm δ y = α.toPerm δ (x - y))
    (hβ_sub : ∀ (δ : (G ⧸ (U : Subgroup G)) ⧸ S) (x y : V),
      β.toPerm δ x - β.toPerm δ y = α.toPerm δ (x - y))
    (B : DiscreteModule R G)
    (hα : (letI := α; B.diagonalPermModule U S V).FiniteKilledFixedInj l U z 1)
    (hβ : (letI := β; B.diagonalPermModule U S V).FiniteKilledFixedInj l U z 1) :
    φ (letI := α; B.diagonalPermModule U S V) hα =
      φ (letI := β; B.diagonalPermModule U S V) hβ := by sorry

end Multiplicative

variable (R) in

lemma IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective (l : ℕ) [Fact l.Prime]
    (U : OpenNormalSubgroup G) {z : G} {A : DiscreteModule R G}
    (φ : ∀ A : DiscreteModule R G, A.FiniteKilledFixedInj l U z 1 → ℚ≥0)
    [IsTopologicalGroup G] [CompactSpace G] (hz_central : ∀ g : G, ⁅z, g⁆ ∈ U)
    (h_mul : IsMultiplicative φ) (hA : A.FiniteKilledFixedInj l U z 1)
    (h_higman : ∀ {B : DiscreteModule R G} (hB : B.FiniteKilledFixedInj l U z 1),
      B.IsHigmanProjective U → φ B hB = 1) :
    φ A hA = 1 := by sorry

end New.DiscreteModule
