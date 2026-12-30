import Lib.Adelic.Unitary.RationalPoints
import Lib.General.NumberTheory.SUnitsAndClassNumber

noncomputable section

section Transference

open Module Submodule MeasureTheory LinearMap.BilinForm Matrix

namespace New

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma minkowski_pow_le_abs_det [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m)
    {o : OrthonormalBasis (Fin m) ℝ E} {b : Basis (Fin m) ℝ E}
    (h_long : ∀ y ∈ span ℤ (Set.range b), y ≠ 0 → ρ ≤ ‖y‖) :
    (ρ / √m) ^ m ≤ |det (of fun i : Fin m ↦ o.repr (b i))| := by sorry

lemma span_eq_top_of_le_norm_dual (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) :
    span ℝ (Λ : Set E) = ⊤ := by sorry

lemma weak_transference (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (hm : 0 < finrank ℝ E) :
    ∃ b ∈ Λ, b ≠ 0 ∧ ‖b‖ < 2 * finrank ℝ E / ρ := by sorry

lemma weak_transference_covering_radius (Λ : Submodule ℤ E) [Module.Finite ℝ E] {ρ : ℝ}
    (hρ : 0 < ρ) (h_dual : ∀ y ∈ dualSubmodule (innerₗ E) Λ, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ Λ, ‖u - x‖ ≤ finrank ℝ E ^ 2 / ρ := by sorry

lemma span_norm_le_eq_top_of_covering [Module.Finite ℝ E] {S : Set E} {r : ℝ} (hr : 0 < r)
    (h_cover : ∀ u : E, ∃ x ∈ S, ‖u - x‖ ≤ r) :
    span ℝ {x ∈ S | ‖x‖ ≤ 3 * r} = ⊤ := by sorry

end New

end Transference

section Height

open NumberField Matrix

namespace New

variable {n : Type _} [Fintype n] [DecidableEq n]
  {R : Type _} [CommRing R] [StarRing R] {m : Type _} (A : Matrix n m R)
  {E : Type*} [Field E] [CMType E]

def dilationGroup {J : Matrix n n R} : Subgroup (U J × Rˣ) :=
  Subgroup.ofDiv
    {g : U J × Rˣ |
      ((g.1 : GL n R) : Matrix n n R) * A = g.2 • A ∧
      ∀ v w : Matrix n n R, Aᴴ * (J * v) = 0 → Aᴴ * (J * w) = 0 →
        wᴴ * (J * (((g.1 : GL n R) : Matrix n n R) * v)) = wᴴ * (J * v)}
    ⟨1, by simp⟩ <| by
      rintro ⟨g, c⟩ ⟨hg_scale, hg_form⟩ ⟨k, d⟩ ⟨hk_scale, hk_form⟩
      let M (u : U J) : Matrix n n R := (u : GL n R)
      have M_mul (u u' : U J) : M (u * u') = M u * M u' := rfl
      change M g * A = c • A at hg_scale
      change M k * A = d • A at hk_scale
      refine ⟨?_, fun v w hv hw ↦ ?_⟩
      ·
        change M (g * k⁻¹) * A = (c * d⁻¹) • A
        rw [← smul_left_cancel_iff d, ← Matrix.mul_smul, ← hk_scale, ← Matrix.mul_assoc, ← M_mul,
          inv_mul_cancel_right, hg_scale, smul_smul, mul_comm c, mul_inv_cancel_left]
      ·
        have h_cancel : M k * (M k⁻¹ * v) = v := by simp [M, ← mul_assoc]
        have h_orth : Aᴴ * (J * (M k⁻¹ * v)) = 0 := by

          rw [← Matrix.mul_assoc, ← U.gram_invariant k A]
          simp [M, hk_scale, Matrix.mul_assoc, Units.smul_def, hv]

        change wᴴ * (J * (M (g * k⁻¹) * v)) = wᴴ * (J * v)
        rw [M_mul, mul_assoc, hg_form _ w h_orth hw, ← hk_form _ w h_orth hw, h_cancel]

namespace Space

variable {s : n → ℤˣ} (V : Space E n s)

def archCoords : (n → E) →+ EuclideanSpace ℂ (InfinitePlace E × n) :=
  AddMonoidHom.mk'
    (fun y : n → E ↦ WithLp.toLp 2 fun p : InfinitePlace E × n ↦ (V.vecAtPoint y p.2).1 p.1)
    (by aesop)

abbrev latticeBall (r : ℝ) : Set (n → E) := {y ∈ V.baseLattice | ‖V.archCoords y‖ ≤ r}

def firstMinimum : ℝ :=
  sInf (insert 1 ((fun y : n → E ↦ ‖V.archCoords y‖) '' {y ∈ V.baseLattice | y ≠ 0}))

def height (g : G E s) : ℝ := (V.move g).firstMinimum⁻¹

def IsModerate (F : G E s → ℂ) : Prop :=
  ∃ (C : ℝ) (B : ℕ), ∀ g : G E s, ‖F g‖ ≤ C * V.height g ^ B

def IsRapid (F : G E s → ℂ) : Prop := ∀ B : ℕ, ∃ C : ℝ, ∀ g : G E s, ‖F g‖ * V.height g ^ B ≤ C

end Space

end New

end Height

section FirstMinimum

open EuclideanSpace Matrix Finset ComplexOrder Norms.L2Operator Prod

namespace New.Space

variable {E : Type*} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
variable {s : n → ℤˣ} {V : Space E n s}
variable {m : Type*} [Fintype m]

lemma stdForm_dotProduct_fst (a b : n → 𝔸 E) (w : NumberField.InfinitePlace E) :
    (star a ⬝ᵥ stdForm E s *ᵥ b).1 w =
      star (fun i : n ↦ (a i).1 w) ⬝ᵥ signMatrix s *ᵥ fun i : n ↦ (b i).1 w := by sorry

lemma eq_zero_of_vecAtPoint_fst_eq_zero {a : n → E} {w : NumberField.InfinitePlace E}
    (h : (fun i : n ↦ (V.vecAtPoint a i).1 w) = 0) :
    a = 0 := by sorry

lemma vecAtPoint_move (g : G E s) (ξ : n → E) :
    (V.move g).vecAtPoint ξ = g⁻¹.adeleMatrix *ᵥ V.vecAtPoint ξ := by sorry

lemma move_ratEmbed_mul_vecAtPoint_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    (V.move (V.ratEmbed γ * g)).vecAtPoint ((γ : Matrix n n E) *ᵥ y) =
      (V.move g).vecAtPoint y := by sorry

lemma baseLattice_move_ratEmbed_mul (γ : U V.J) (g : G E s) :
    ((V.move (V.ratEmbed γ * g)).baseLattice : Set (n → E)) =
      (fun y : n → E ↦ (γ : Matrix n n E) *ᵥ y) '' (V.move g).baseLattice := by sorry

lemma norm_archCoords_move_ratEmbed_mul_mulVec (γ : U V.J) (g : G E s) (y : n → E) :
    ‖(V.move (V.ratEmbed γ * g)).archCoords ((γ : Matrix n n E) *ᵥ y)‖ =
      ‖(V.move g).archCoords y‖ := by sorry

lemma exists_smul_mem_baseLattice (ξ : n → E) : ∃ N : ℕ, N ≠ 0 ∧ N • ξ ∈ V.baseLattice := by sorry

lemma le_firstMinimum_iff {l : ℝ} :
    l ≤ V.firstMinimum ↔
      l ≤ 1 ∧ ∀ y : n → E, y ∈ V.baseLattice → y ≠ 0 → l ≤ ‖V.archCoords y‖ := by sorry

lemma firstMinimum_le {y : n → E} (hy : y ∈ V.baseLattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ ‖V.archCoords y‖ := by sorry

@[simp]
lemma firstMinimum_le_one : V.firstMinimum ≤ 1 := by sorry

lemma mem_baseLattice_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ}
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η)
    (hk_int : ∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) (hη : η ∈ W.baseLattice) :
    ξ ∈ V.baseLattice := by sorry

lemma norm_archCoords_le_of_vecAtPoint_eq [DecidableEq m] {ξ : n → E}
    {t : m → ℤˣ} {W : Space E m t} {η : m → E} {k : Matrix n m (𝔸 E)} {N : ℕ} {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by sorry

lemma mem_and_norm_le_of_vecAtPoint [DecidableEq m] (ξ : n → E)
    {t : m → ℤˣ} (W : Space E m t) (η : m → E) (k : Matrix n m (𝔸 E)) (N : ℕ) {c : ℝ}
    (hk_norm : ∀ w : NumberField.InfinitePlace E, ‖k.map fun a : 𝔸 E ↦ a.1 w‖ ≤ c)
    (h_crd : V.vecAtPoint ξ = N • k *ᵥ W.vecAtPoint η) :
    ((∀ (i : n) (j : m), N * (k i j).2 ∈ Ô E) → η ∈ W.baseLattice → ξ ∈ V.baseLattice) ∧
    ‖V.archCoords ξ‖ ≤ N * c * ‖W.archCoords η‖ := by sorry

lemma exists_smul_mulVec_mem_latticeBall {Ω : Set (Gf E n)} (hΩ : IsCompact Ω) :
    ∃ c ≠ (0 : ℕ), ∀ {γ : U V.J} {g g' : G E s} {R : ℝ},
      (g⁻¹ * V.ratEmbed γ * g').2 ∈ Ω →
      (∀ w : NumberField.InfinitePlace E,
        ‖(((g⁻¹ * V.ratEmbed γ * g').1 w).val.val : Matrix n n ℂ)‖ ≤ R) →
      ∀ y : n → E, y ∈ (V.move g').baseLattice →
        (c : E) • γ *ᵥ y ∈ (V.move g).latticeBall (c * R * ‖(V.move g').archCoords y‖) := by sorry

variable (V) in

lemma isIntegral_form {a b : n → E} (ha : a ∈ V.baseLattice) (hb : b ∈ V.baseLattice) :
    IsIntegral ℤ (star a ⬝ᵥ V.J *ᵥ b) := by sorry

variable (V) in

def coordsAt (w : NumberField.InfinitePlace E) (a : n → E) : EuclideanSpace ℂ n :=
  .toLp 2 fun i : n ↦ (V.vecAtPoint a i).1 w

variable (V) in

lemma norm_coordsAt_le (w : NumberField.InfinitePlace E) (a : n → E) :
    ‖V.coordsAt w a‖ ≤ ‖V.archCoords a‖ := by sorry

variable (V) in

lemma norm_form_le (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.coordsAt w a‖ * ‖V.coordsAt w b‖ := by sorry

variable (V) in

lemma norm_form_le_norm_archCoords_mul (w : NumberField.InfinitePlace E) (a b : n → E) :
    ‖Φ w (star a ⬝ᵥ V.J *ᵥ b)‖ ≤ ‖V.archCoords a‖ * ‖V.archCoords b‖ := by sorry

lemma form_eq_zero_of_norm_mul_lt_one {a b : n → E} (ha : a ∈ V.baseLattice)
    (hb : b ∈ V.baseLattice) (h_short : ‖V.archCoords a‖ * ‖V.archCoords b‖ < 1) :
    star a ⬝ᵥ V.J *ᵥ b = 0 := by sorry

lemma eq_zero_of_isotropic_of_definite {s : n → ℤˣ} {V : Space E n s}
    (h_definite : ∀ i j : n, s i = s j) (ξ : n → E) (h_iso : star ξ ⬝ᵥ V.J *ᵥ ξ = 0) :
    ξ = 0 := by sorry

lemma one_le_firstMinimum (h_definite : ∀ i j : n, s i = s j) : 1 ≤ V.firstMinimum := by sorry

lemma firstMinimum_move_eq_one (h_definite : ∀ i j : n, s i = s j) (g : G E s) :
    (V.move g).firstMinimum = 1 := by sorry

variable (V) in

lemma finite_latticeBall (r : ℝ) : (V.latticeBall r).Finite := by sorry

lemma norm_archCoords_pos {y : n → E} (hy_ne : y ≠ 0) : 0 < ‖V.archCoords y‖ := by sorry

lemma firstMinimum_pos : 0 < V.firstMinimum := by sorry

end New.Space

end FirstMinimum

section ShortBasis

open NumberField Matrix Submodule Fintype Finset RealInnerProductSpace Prod

namespace New.Space

variable {E n : Type*} [Field E] [CMType E]
variable [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)
variable {N : ℕ} [NeZero N]

lemma smul_mem_baseLattice_of_trace_int {d : 𝓞 E} (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    {a : n → E} (h_trace : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, (Algebra.trace ℚ E (star ξ ⬝ᵥ V.J *ᵥ a) : ℝ) = k) :
    d.val • a ∈ V.baseLattice := by sorry

lemma inner_archCoords_two_div_smul (d : E) (x : EuclideanSpace ℂ (InfinitePlace E × n))
    (ξ : n → E) : ⟪x, V.archCoords ((2 / d) • ξ)⟫ = ∑ w : InfinitePlace E,
      2 * (∑ i : n, star ((V.vecAtPoint ξ i).1 w) * (x ⟨w, i⟩ / star (Φ w d))).re := by sorry

lemma firstMinimum_le_norm_of_inner_int {d : 𝓞 E} (hd : d ≠ 0)
    (h_diff : d ∈ differentIdeal ℤ (𝓞 E)) {x : EuclideanSpace ℂ (InfinitePlace E × n)}
    (hx_ne : x ≠ 0)
    (h_int : ∀ ξ : n → E, ξ ∈ V.baseLattice →
      ∃ k : ℤ, ⟪x, V.archCoords ((2 / d.val) • ξ)⟫ = k) :
    V.firstMinimum ≤ ‖x‖ := by sorry

lemma exists_norm_sub_archCoords_le {d : 𝓞 E} (hd : d ≠ 0) (h_diff : d ∈ differentIdeal ℤ (𝓞 E))
    (u : EuclideanSpace ℂ (InfinitePlace E × n)) :
    ∃ a ∈ V.baseLattice, ‖u - V.archCoords ((2 / d.val) • a)‖ ≤
      (2 * (Core.numInfPlaces E * Fintype.card n)) ^ 2 / V.firstMinimum := by sorry

lemma span_eq_top_of_span_archCoords {S : Set (n → E)}
    (h_span : span ℝ (V.archCoords '' S) = ⊤) : span E S = ⊤ := by sorry

section

variable {E n : Type*} [Field E] [NumberField E] [Fintype n]

instance : NeZero (differentIdeal ℤ (𝓞 E)).absNorm := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["E", "inst._@.Lib.Adelic.Reduction.FirstMinimumShortBases.4078718853._hygCtx._hyg.36", "inst._@.Lib.Adelic.Reduction.FirstMinimumShortBases.4078718853._hygCtx._hyg.39"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

variable (E n) in

noncomputable abbrev shortBasisConst (N : ℕ) : ℕ :=
  6 * N * (Core.numInfPlaces E * Fintype.card n) ^ 2

end

lemma exists_short_basis (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    ∃ Y : GL n E, ∀ j : n,
      Y.val.col j ∈ V.latticeBall (shortBasisConst E n N / V.firstMinimum) := by sorry

lemma exists_short_basis_stdSpace (h_diff : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : Gf E n) :
    ∃ Y : GL n E,
      IsIntMatrix (Ô E)
        ((g⁻¹.val.val : Matrix n n (𝔸f E)) * Y.val.map (algebraMap E (𝔸f E))) ∧
      ∀ (φ : E →+* ℂ) (i j : n), ‖φ (Y i j)‖ ≤ shortBasisConst E n N := by sorry

end New.Space

end ShortBasis

section FirstMinimumSum

open Function New Space EuclideanSpace

lemma New.Rows.inf_le_firstMinimum_sum {E n n' : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {g : G E s}
    {h : G E s'} {V : Space E n s} {W : Space E n' s'} :
    (V.move g).firstMinimum ⊓ (W.move h).firstMinimum ≤
      ((V.sum W).move (G.sum (g, h))).firstMinimum := by sorry

end FirstMinimumSum

end
