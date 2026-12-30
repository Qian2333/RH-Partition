import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.Weil.DualPair.Defs

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

noncomputable def Space.coordMatrix : Matrix n q (𝔸 E) :=
  g⁻¹.adeleMatrix * (S.x⁻¹.val * c.map toAdele)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

lemma Space.mul_coordMatrix_ne_zero (hc : c ≠ 0) (X : GL p (𝔸 E)) {M : Matrix p n (𝔸f E)}
    (hM : HasLeftInv (M.map φ)) :
    (X.val.map snd)ᴴ * (M * (S.coordMatrix g c).map snd) ≠ 0 := by sorry

lemma Space.coordMatrix_mul_ne_zero (hc : c ≠ 0) (X : GL p (𝔸 E)) {M : Matrix n p (𝔸f E)}
    (hM : HasLeftInv (M.map φ)ᵀ) :
    ((S.coordMatrix g c).map snd)ᴴ * (M * X.val.map snd) ≠ 0 := by sorry

lemma Space.exists_short_isotropic (h_ht : 2 < S.height g) :
    ∃ x : Matrix n Unit E, x ≠ 0 ∧ xᴴ * S.J * x = 0 ∧
      ∀ j : Unit, x.col j ∈ (S.move g).latticeBall (2 / S.height g) := by sorry

variable [WeilData E] [Fintype q] {S T}

@[simp]
lemma apply_vecAtPoint (f : 𝒮 S) (γ : n → E) : f (S.vecAtPoint γ) = f 0 := by sorry

theorem Space.map_eq_zero_of_support_not_orthogonal {E n X : Type*} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [NormedAddCommGroup X] [NormedSpace ℂ X] {s : n → ℤˣ}
    {V : Space E n s} {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ] (I : Submodule (𝔸 E) (n → 𝔸 E))
    {A : 𝒮 V →L[ℂ] X} (hA : ∀ z ∈ I, ∀ f : 𝒮 V, A (V.ϱ z f) = A f)
    (h_supp : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ z ∈ I, star (fun k : n ↦ (z k).2) ⬝ᵥ y ≠ 0)
    (f : 𝒮 V) : A (V.schrodingerOp P Ψ f) = 0 := by sorry

section Supports

variable {S : Space E n s} {T : Space E n' s'}

noncomputable abbrev shiftMatrix (s : n → ℤˣ) (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) :
    Matrix (n' × n) (p × q) (𝔸 E) :=
  X ⊗ₖ (Yᴴ * stdForm E s)ᵀ

lemma map_schrodingerOp_eq_zero_of_invariant {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat P Ψ]
    (X : Matrix n' p (𝔸 E)) (Y : Matrix n q (𝔸 E)) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (z : p × q → 𝔸 E) (f : 𝒮 (S.hom T)), ℓ (ϱ (S.hom T) (shiftMatrix s X Y *ᵥ z) f) = ℓ f)
    (h_supp : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → (X.map snd)ᴴ * (vecToMatrix y * Y.map snd) ≠ 0)
    (f : 𝒮 (S.hom T)) : ℓ (schrodingerOp (S.hom T) P Ψ f) = 0 := by sorry

end Supports

section AdelicPoints

variable {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype ι] {s : n → ℤˣ}
  (V : Space E n s)

noncomputable def Space.adelicPoints (Z : Submodule E (n → E)) : Submodule (𝔸 E) (n → 𝔸 E) :=
  Submodule.span (𝔸 E) (V.vecAtPoint '' Z)

noncomputable def Space.ratPoints (Z : Submodule E (n → E)) : AddSubgroup (V.adelicPoints Z) where
  carrier := {x : V.adelicPoints Z | ∃ γ ∈ Z, V.vecAtPoint γ = x}
  add_mem' := by
    rintro x y ⟨γ, hγ, hx⟩ ⟨η, hη, hy⟩
    exact ⟨γ + η, add_mem hγ hη, by simp [hx, hy]⟩
  zero_mem' := ⟨0, zero_mem Z, map_zero _⟩
  neg_mem' := by
    rintro x ⟨γ, hγ, hx⟩
    exact ⟨-γ, neg_mem hγ, by simp [hx]⟩

lemma Space.mem_adelicPoints_span_range_iff {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) (x : n → 𝔸 E) :
    x ∈ V.adelicPoints (Submodule.span E (Set.range z)) ↔
      ∃ c : ι → 𝔸 E, ∑ i : ι, c i • V.vecAtPoint (z i) = x := by sorry

lemma exists_toAdele_add_eq_nsmul (E : Type) [Field E] [CMType E] :
    ∃ R : ℝ, 0 < R ∧ ∀ M : ℕ, M ≠ 0 → ∀ c : 𝔸 E,
      ∃ (a : E) (w : 𝔸 E), toAdele a + c = M • w ∧ ‖w.1‖ ≤ R ∧ w.2 ∈ Ô E := by sorry

noncomputable def Space.adelicCombination (z : ι → n → E) :
    (ι → 𝔸 E) →+ V.adelicPoints (Submodule.span E (Set.range z)) :=
  .mk' (fun c : ι → 𝔸 E ↦ ⟨∑ i : ι, c i • V.vecAtPoint (z i),
      (V.mem_adelicPoints_span_range_iff z _).2 ⟨c, rfl⟩⟩)
    fun c c' ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])

lemma Space.continuous_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Continuous (V.adelicCombination z) := by sorry

lemma Space.adelicCombination_surjective {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    Function.Surjective (V.adelicCombination z) := by sorry

lemma Space.ratVectors_le_comap_adelicCombination {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) :
    New.ratVectors E ι ≤
      (V.ratPoints (Submodule.span E (Set.range z))).comap (V.adelicCombination z) := by sorry

lemma Space.compactSpace_adelicPoints_quotient {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} (V : Space E n s) (Z : Submodule E (n → E)) :
    CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := by sorry

noncomputable def Space.subspaceMean (Z : Submodule E (n → E)) (F : (n → 𝔸 E) → ℂ) : ℂ :=
  haveI : CompactSpace (V.adelicPoints Z ⧸ V.ratPoints Z) := V.compactSpace_adelicPoints_quotient Z
  quotMean (V.ratPoints Z) fun x : V.adelicPoints Z ↦ F x

lemma Space.subspaceMean_span_range {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) {F : (n → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (V.ratPoints (Submodule.span E (Set.range z)))
      fun x : V.adelicPoints (Submodule.span E (Set.range z)) ↦ F x) :
    V.subspaceMean (Submodule.span E (Set.range z)) F =
      quotMean (New.ratVectors E ι) fun c : ι → 𝔸 E ↦ F (∑ i : ι, c i • V.vecAtPoint (z i)) := by sorry

end AdelicPoints

section IsotropicShifts

lemma Space.rho_add_of_mem_adelicPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {x y : n → 𝔸 E}
    (hx : x ∈ V.adelicPoints Z) (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) :
    V.ϱ (x + y) f = V.ϱ x (V.ϱ y f) := by sorry

lemma Space.isContPeriodic_ratPoints {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) (f : 𝒮 V) :
    IsContPeriodic (V.ratPoints Z) fun x : V.adelicPoints Z ↦ Λ (V.ϱ x f) := by sorry

lemma Space.exists_eq_subspaceMean {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) :
    ∃ Λ₀ : 𝒮 V →L[ℂ] ℂ, ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f) := by sorry

lemma Space.subspaceMean_rho {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {Z : Submodule E (n → E)}
    (h_iso : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) {Λ Λ₀ : 𝒮 V →L[ℂ] ℂ}
    (h_inv : ∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f)
    (h_mean : ∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f))
    {y : n → 𝔸 E} (hy : y ∈ V.adelicPoints Z) (f : 𝒮 V) : Λ₀ (V.ϱ y f) = Λ₀ f := by sorry

lemma Space.exists_rho_nsmul_eq_self {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V}
    (hf₀ : f₀ ∈ V.finitePart) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ u : n → 𝔸 E, (∀ k : n, (u k).2 ∈ Ô E) →
      V.ϱ (fun k : n ↦ (0, ((M • u) k).2)) f₀ = f₀ := by sorry

lemma Space.exists_rho_eq_realHeisenbergOp {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G E s) (δ : ℝ) (z : ι → n → E), 0 ≤ δ →
      (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      ∀ x ∈ V.adelicPoints (Submodule.span E (Set.range z)),
      ∃ γ ∈ Submodule.span E (Set.range z), ∃ y : NumberField.InfinitePlace E × n → ℂ,
        ‖y‖ ≤ C * δ ∧
        ∀ v : fockSpace (realSigns E s),
          V.ϱ (g⁻¹.adeleMatrix *ᵥ (V.vecAtPoint γ + x)) (V.integrated v f₀) =
            V.integrated (realHeisenbergOp y v) f₀ := by sorry

lemma Space.rho_omega {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (g : G E s) (x : n → 𝔸 E) (f : 𝒮 V) :
    V.ϱ x (V.ω g f) = V.ω g (V.ϱ (g⁻¹.adeleMatrix *ᵥ x) f) := by sorry

lemma Space.exists_norm_le_of_differences {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ (f : 𝒮 V) (B : ℝ),
        (∀ x ∈ V.adelicPoints Z, ‖Λ (V.ω g f) - Λ (V.ϱ x (V.ω g f))‖ ≤ B) → ‖Λ (V.ω g f)‖ ≤ B) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖Λ (V.ω g (V.integrated v f₀))‖ ≤ C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by sorry

theorem Space.exists_norm_sub_subspaceMean_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {f₀ : 𝒮 V} (hf₀ : f₀ ∈ V.finitePart)
    (l : ℕ) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (δ : ℝ) (z : ι → n → E) (Z : Submodule E (n → E)) (Λ Λ₀ : 𝒮 V →L[ℂ] ℂ),
      0 ≤ δ → (∀ i : ι, z i ∈ (V.move g).latticeBall δ) →
      Submodule.span E (Set.range z) = Z →
      (∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.J *ᵥ η = 0) →
      (∀ γ ∈ Z, ∀ f : 𝒮 V, Λ (V.ϱ (V.vecAtPoint γ) f) = Λ f) →
      (∀ f : 𝒮 V, Λ₀ f = V.subspaceMean Z fun x : n → 𝔸 E ↦ Λ (V.ϱ x f)) →
      ∀ v : fockSpace (realSigns E s), fockMoment l v ≠ ⊤ →
      ‖(Λ - Λ₀) (V.ω g (V.integrated v f₀))‖ ≤
        C * ‖Λ ∘L V.ω g‖ * δ ^ l * (fockMoment l v).toReal := by sorry

end IsotropicShifts

end KernelDecay

end New

end
