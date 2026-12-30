import Lib.Adelic.Unitary.WeakApproximation

open Matrix Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

lemma U.mem_range_sum_left {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R} {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'')
    {g : U J''} (hJ' : IsUnit J') :
    (∃ a : U J, sum h (a, 1) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₂ = fromRows 0 1 := by sorry

lemma U.mem_range_sum_right {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R} {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'')
    {g : U J''} (hJ : IsUnit J) :
    (∃ a : U J', sum h (1, a) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₁ = fromRows 1 0 := by sorry

lemma U.exists_sum_eq_iff_toCols_eq {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R}
    {J' : Matrix m m R}
    {J'' : Matrix (n ⊕ m) (n ⊕ m) R} (h : fromBlocks J 0 0 J' = J'') {g : U J''} :
    (IsUnit J' → ((∃ a : U J, sum h (a, 1) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₂ = fromRows 0 1)) ∧
    (IsUnit J → ((∃ a : U J', sum h (1, a) = g) ↔
      (g : Matrix (n ⊕ m) (n ⊕ m) R).toCols₁ = fromRows 1 0)) := by sorry

@[fun_prop]
lemma G.isClosedEmbedding_sum : IsClosedEmbedding (sum : G E s × G E t → G E (s ⊕ᵥ t)) := by sorry

@[fun_prop]
lemma G.continuous_reindex (e : n ≃ m) (h : s ∘ e.symm = t) :
    Continuous (reindex e h : G E s → G E t) := by sorry

@[fun_prop]
lemma G.continuous_neg : Continuous (neg : G E s → G E (-s)) := by sorry

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

@[ext]
lemma ext {V V' : Space E n s} (h : V.x = V'.x) : V = V' := by sorry

@[local simp]
lemma mem_Gamma_iff_range {g : G E s} :
    g ∈ V.Γ ↔ ∀ i j : n, (V.x * g.adeleMatrix * V.x⁻¹) i j ∈ toAdele.range := by sorry

protected lemma witt {X Y : Matrix n m E} (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * V.J * X = Yᴴ * V.J * Y) :
    ∃ g : U V.J, (g : Matrix n n E) * X = Y := by sorry

lemma ratEmbed_mulVec_vecAtPoint (γ : U V.J) (y : n → E) :
    (V.ratEmbed γ).adeleMatrix *ᵥ V.vecAtPoint y = V.vecAtPoint (γ *ᵥ y) := by sorry

lemma stdForm_vecAtPoint (y z : n → E) :
    star (V.vecAtPoint y) ⬝ᵥ stdForm E s *ᵥ V.vecAtPoint z =
      toAdele (star y ⬝ᵥ V.J *ᵥ z) := by sorry

lemma vecAtPoint_injective : Function.Injective V.vecAtPoint := by sorry

lemma sum_ratEmbed (γ : U V.J × U W.J) :
    (V.sum W).ratEmbed (U.sum rfl γ) = G.sum (V.ratEmbed γ.1, W.ratEmbed γ.2) := by sorry

lemma sum_vecAtPoint (y : n → E) (z : m → E) :
    (V.sum W).vecAtPoint (y ⊕ᵥ z) = V.vecAtPoint y ⊕ᵥ W.vecAtPoint z := by sorry

lemma sum_mem_Gamma {g : G E s × G E t} : G.sum g ∈ (V.sum W).Γ ↔ g.1 ∈ V.Γ ∧ g.2 ∈ W.Γ := by sorry

lemma signedSpace_eq_reindex [HasPrimitiveRoot5040 E] {e : n ≃ m} {h : s ∘ e.symm = t}
    (hV : V.x = (signedSpace E s).x) : signedSpace E t = V.reindex e h := by sorry

lemma mem_move_Gamma (a : G E s) {g : G E s} : g ∈ (V.move a).Γ ↔ a * g * a⁻¹ ∈ V.Γ := by sorry

end Space

end New
