import Lib.ClassField.Global.CMSplittingCharacters

section SumOfTwoSquares

open Algebra QuadraticAlgebra Set NumberField

lemma New.exists_norm_eq_of_forall_mem_closure {M : Type} [Field M] [NumberField M] {x : M}
    (hx_pos : IsTotallyPositive x)
    (h_local : ∀ w : FinPlace M, algebraMap M (LocField w) x ∈
      closure (range fun z : QuadraticAlgebra M (-1) 0 ↦ algebraMap M (LocField w) z.norm)) :
    ∃ z : QuadraticAlgebra M (-1) 0, z.norm = x := by sorry

lemma New.exists_norm_eq_sq_add_sq {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (x : E) :
    ∃ a b : maximalRealSubfield E, norm (maximalRealSubfield E) x = a ^ 2 + b ^ 2 := by sorry

lemma New.mem_closure_range_norm_of_apply_eq {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] {a : 𝔸f E} (ha_real : star a = a)
    (ha_unit : ∀ w : FinPlace E, Valued.v (a w) = 1) {u : FinPlace E}
    {v : FinPlace (maximalRealSubfield E)}
    (hu : u.comap (algebraMap (maximalRealSubfield E) E) = v) {s : maximalRealSubfield E}
    (ha_u : a u = algebraMap E (u.adicCompletion E) (algebraMap (maximalRealSubfield E) E s)) :
    algebraMap (maximalRealSubfield E) (LocField v) s ∈ closure (range fun x : E ↦
      algebraMap (maximalRealSubfield E) (LocField v) (norm (maximalRealSubfield E) x)) := by sorry

lemma New.exists_sq_add_sq_quadraticAlgebra {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    (p q B : maximalRealSubfield E) {S : Set (FinPlace E)} (hp_pos : IsTotallyPositive p)
    (hp_unit : ∀ w ∉ S, w.valuation E p = 1) (hq_unit : ∀ w ∈ S.conjClosure, w.valuation E q = 1) :
    ∃ z : QuadraticAlgebra (QuadraticAlgebra (maximalRealSubfield E) (q * p - B ^ 2) 0) (-1) 0,
      z.norm = ⟨p, 0⟩ := by sorry

end SumOfTwoSquares

namespace New

open NumberField Matrix Cohomology Complex Set Function

variable {E : Type} {n : Type*} {s : n → ℤˣ} [Field E] [CMType E] [Fintype n] [DecidableEq n]

lemma Core.exists_norm_eq_norm_one_add_mul (σ : Matrix Unit Unit (𝔸 E)) :
    ∃ a b : Matrix Unit Unit (𝔸 E), 1 + σ * a = b ∧ aᴴ * a = bᴴ * b := by sorry

lemma Core.exists_form_pos_and_unit {K : Matrix n n E} (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) {S : Set (FinPlace E)} (hS : S.Finite) :
    ∃ u : Matrix n Unit E,
      (∀ w : InfinitePlace E, 0 < (Φ w ((uᴴ * (K * u)) () ())).re) ∧
      ∀ w ∈ S.conjClosure, w.valuation E ((uᴴ * (K * u)) () ()) = 1 := by sorry

lemma Core.exists_form_eq_one [HasPrimitiveRoot5040 E]
    (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit (𝔸 E))
    (hz : zᴴ * K.map toAdele * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by sorry

private lemma Core.conjTranspose_one_add_mul_mul_self {R : Type*} [CommRing R] [StarRing R] {c : R}
    {D : Matrix n n R} {u : Matrix n Unit R} (hu : uᴴ * u = 1) (h_column : D * u = c • u)
    (h_row : uᴴ * D = c • uᴴ) (ρ : Matrix Unit n R) :
    (1 + u * ρ)ᴴ * D * (1 + u * ρ) = D + c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) := by sorry

private lemma Core.exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {c : E}
    (hc_star : star c = c) (hc : c * c = 1) {w : Matrix n Unit E} (hw : wᴴ * (c • J) * w = 1)
    (A : Matrix n n E) (j : n) :
    ∃ A' : Matrix n n E,
      A'ᴴ * J * A' = Aᴴ * (J - c • J * w * wᴴ * J) * A + Matrix.single j j c := by sorry

variable [HasPrimitiveRoot5040 E]

lemma Core.exists_rat_frame_of_adelic (t : Finset n) {J : Matrix n n E} {X : Matrix n n (𝔸 E)}
    (hJ : Jᴴ = J) (hX : Xᴴ * J.map toAdele * X = ∑ i ∈ t, Matrix.single i i (s i : 𝔸 E)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = ∑ i ∈ t, Matrix.single i i (s i : E) := by sorry

lemma Space.landherr (V W : Space E n s) : ∃ a : GL n E, a.valᴴ * V.J * a = W.J := by sorry

lemma Space.exists_x_eq_and_ratEmbed_conj_eq (V W : Space E n s) :
    ∃ (a : GL n E) (g : G E s) (h : a.valᴴ * V.J * a = W.J),
      W.x = (a.map toAdele)⁻¹ * V.x * g.toUnitary ∧
      ∀ γ : U W.J, V.ratEmbed (U.conj a h γ) = g * W.ratEmbed γ * g⁻¹ := by sorry

end New

section UnitaryHassePrinciple

open NumberField Matrix Polynomial UniqueFactorizationMonoid ComplexOrder ComplexEmbedding
  Module Function IsGalois

namespace New

variable {E E' n : Type} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E'] [IsGalois E E'] [Fintype n] [DecidableEq n] {σ : Gal(E'/E)}

open scoped Classical in

@[simp]
lemma aeval_radical_charpoly [IsCMField E] {M : Matrix n n E} [IsStarNormal M] :
    aeval M (radical M.charpoly) = 0 := by sorry

lemma mem_range_algebraMap_of_fixed_of_prime (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : E'⦄
    (hx : σ x = x) :
    x ∈ (algebraMap E E').range := by sorry

lemma mem_range_finAdeleIncl_of_adeleMap_eq (hσ : σ ≠ 1) [Fact (finrank E E').Prime] ⦃x : 𝔸f E'⦄
    (hx : adeleMap σ x = x) : x ∈ (finAdeleIncl E E').range := by sorry

lemma U.hasse_principle_coboundary [IsCMField E']
    {E : Type} [Field E] [CMType E] [Algebra E E'] [IsGalois E E']
    {σ : Gal(E'/E)} (hσ : σ ≠ 1) [Fact (finrank E E').Prime]
    [HasPrimitiveRoot5040 E] {s : U (1 : Matrix n n E')} (u : Gf E' n)
    (hs : map (algebraMap E' (𝔸f E')) (fun x : E' ↦ (star_algebraMap_finAdele x).symm)
      (one_map_ringHom (algebraMap E' (𝔸f E'))) s = u * (galoisGf σ u)⁻¹)
    (hs_norm : twistedNorm (mapEnd (map_star_CM σ)) (finrank E E') s = 1) :
    ∃ g : U (1 : Matrix n n E'), mapEnd (map_star_CM σ) g = s⁻¹ * g := by sorry

end New

end UnitaryHassePrinciple
