import Lib.Adelic.Landherr
import Lib.Cohomology.Etale.Basic
import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.Weil.MixedModel.IsotropicSplitting

noncomputable section

section MaximalCompact

variable (E : Type*) {n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

noncomputable def New.maxCompact : Subgroup (G E s) :=
  Subgroup.prod (Subgroup.pi Set.univ fun _ : NumberField.InfinitePlace E ↦ maxCompactU s)
    (stdLevel E n)

variable {E s}

lemma New.isCompact_maxCompact : IsCompact (maxCompact E s : Set (G E s)) := by sorry

lemma New.mem_maxCompact_iff_isOrthoIntegral_adeleMatrix {g : G E s} :
    g ∈ maxCompact E s ↔ Exchange.IsOrthoIntegral g.adeleMatrix := by sorry

end MaximalCompact

section SplittingExists

open Matrix ComplexOrder New Exchange Fintype

open scoped Classical in

lemma New.rank_le_card_preimage_of_isotropic {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {s : n → ℤˣ} {X : Matrix n p ℂ} (h_iso : Xᴴ * signMatrix s * X = 0) (ε : ℤˣ) :
    X.rank ≤ card (s ⁻¹' {ε}) := by sorry

open scoped Classical in

lemma New.exists_equiv_hyperbolicSigns {n p : Type*} [Fintype n] [Fintype p] {s : n → ℤˣ}
    (h_card : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n), s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ := by sorry

open scoped Classical in

lemma New.Space.card_le_card_preimage_of_isotropic {E : Type*} [Field E] [CMType E] {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)
    {k : Matrix n p E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0) (ε : ℤˣ) :
    card p ≤ card (s ⁻¹' {ε}) := by sorry

lemma New.Space.exists_splitting {E : Type} [Field E] [CMType E] [WeilData E] {n : Type*}
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {p : Type} [Fintype p] [DecidableEq p]
    (V : Space E n s) {k : Matrix n p E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : Space E (Fin m) s₀) (D : V.Splitting V₀ p), D.k = k := by sorry

variable {E : Type*} [Field E] [CMType E] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}

lemma New.Space.card_eq_of_perp_subset (V : Space E n s) (V₀ : Space E n₀ s₀)
    {k l : Matrix n p E} {i : Matrix n n₀ E} (h_kk : kᴴ * V.J * k = 0) (h_ll : lᴴ * V.J * l = 0)
    (h_lk : lᴴ * V.J * k = 1) (h_ii : iᴴ * V.J * i = V₀.J) (h_ik : iᴴ * V.J * k = 0)
    (h_il : iᴴ * V.J * l = 0)
    (h_perp : ∀ y : n → E,
      (kᴴ * V.J) *ᵥ y = 0 → ∃ (a : p → E) (b : n₀ → E), y = k *ᵥ a + i *ᵥ b) :
    card n = card n₀ + 2 * card p := by sorry

lemma New.Space.exists_splitting_of_perp_eq (V : Space E n s) (V₀ : Space E n₀ s₀)
    {k : Matrix n p E} {i : Matrix n n₀ E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0)
    (h_isom : iᴴ * V.J * i = V₀.J)
    (h_perp : ∀ y : n → E,
      (kᴴ * V.J) *ᵥ y = 0 ↔ ∃ (a : p → E) (b : n₀ → E), y = k *ᵥ a + i *ᵥ b) :
    ∃ D : V.Splitting V₀ p, D.k = k ∧ D.i = i := by sorry

end SplittingExists

namespace New.Space.Splitting

open Matrix WeilData ComplexOrder G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

variable {H} in
open Exchange in
omit [WeilData E] in

lemma IsAdapted.inv_mul_mem_maxCompact {g g' : G E s} {t : GL p (𝔸 E)} (hg : H.IsAdapted g t)
    (hg' : H.IsAdapted g' t) : g⁻¹ * g' ∈ maxCompact E s := by sorry

variable {H} in
omit [WeilData E] in

lemma IsAdapted.mul_of_mem_maxCompact {h κ : G E s} {γ : GL p (𝔸 E)} (h_adapted : H.IsAdapted h γ)
    (hκ : κ ∈ maxCompact E s) : H.IsAdapted (h * κ) γ := by sorry

def radicalCentre : AddChar (Matrix p p (𝔸 E)) (G E s) where
  toFun M := H.radicalElement 0 (-toAdele (j * 2 : E) • M)
  map_zero_eq_one' := ext_adeleMatrix (by simp [radicalElement])
  map_add_eq_mul' := by simp [radicalElement_mul]

@[simp]
lemma adeleMatrix_radicalCentre (M : Matrix p p (𝔸 E)) :
    (H.radicalCentre M).adeleMatrix = 1 + H.kAdelic * (M - Mᴴ) * H.lCoord := by sorry

lemma mul_radicalCentre {g : G E s} {c : Matrix p p (𝔸 E)} (h : H.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    g * H.radicalCentre M = H.radicalCentre (c * M * cᴴ) * g := by sorry

@[simp]
lemma radicalCentre_mem {M : Matrix p p (𝔸 E)} (hM : M ∈ ratMatrices E p p) :
    H.radicalCentre M ∈ W.Γ := by sorry

@[fun_prop]
lemma continuous_radicalCentre : Continuous H.radicalCentre := by sorry

def centreCoeff (T : Matrix p p E) (D : G E s → ℂ) (g : G E s) : ℂ :=
  quotMean (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦
    stdAddChar E (T.map toAdele * M).trace * D (H.radicalCentre M * g)

omit [WeilData E] in

lemma iwasawa_of_witt {wt : p → ℕ} {S : Type*} [CommRing S] [StarRing S] {A : Matrix n n S}
    {P : Matrix n p S → Prop} {C : Set (U A)} (f : 𝔸 E →+* S) (u : U A)
    (h_triangular : ∀ {X : Matrix n p S}, HasLeftInv X →
      ∃ b ∈ (parabolic wt : Subgroup (GL p S)), P (X * b.val))
    (h_witt : ∀ {X Y : Matrix n p S}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, (κ : Matrix n n S) * X = Y)
    (h_form : H.lCoord.map f = (H.kAdelic.map f)ᴴ * A) :
    ∃ κ ∈ C, ∃ b ∈ (parabolic wt : Subgroup (GL p S)),
      ((u * κ : U A) : Matrix n n S) * H.kAdelic.map f = H.kAdelic.map f * b.val := by sorry

lemma exists_unitary_mul_eq_of_isotropic {s : n → ℤˣ} {A B : Matrix n p ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (hA₀ : Aᴴ * (signMatrix s : Matrix n n ℂ) * A = 0)
    (hB₀ : Bᴴ * (signMatrix s : Matrix n n ℂ) * B = 0) :
    ∃ κ ∈ (maxCompactU s : Set (USign s)), (κ : Matrix n n ℂ) * A = B := by sorry

lemma exists_mem_maxCompact_actsOnFrame (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧ H.ActsOnFrame (g * κ) b.val := by sorry

lemma exists_mem_maxCompact_actsOnFrame_and_eq_one (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧
      H.ActsOnFrame (g * κ) b.val ∧
      (∀ w : NumberField.InfinitePlace E, g.fst w = 1 → κ.fst w = 1) ∧
      ∀ w : FinPlace E, g.snd.atPlace w = 1 → κ.snd.atPlace w = 1 := by sorry

lemma iwasawa (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧
      H.ActsOnFrame (g * κ) b.val ∧
      ∃ (c : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)) (u : G E s₀),
        g * κ = H.radicalElement c z * H.levi (b, u) := by sorry

lemma exists_eq_radicalElement_mul_levi_mul_isAdapted {E n n₀ p : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {W₀ : Space E n₀ s₀} (H : W.Splitting W₀ p) (g : G E s) :
    ∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)) (a : GL p (𝔸 E)) (g₀ : G E s₀) (h : G E s),
      H.IsAdapted h 1 ∧
      g = H.radicalElement c b * H.levi (a, g₀) * h := by sorry

end New.Space.Splitting

end
