import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity

section PeriodMatrixBasis

namespace New.Lift

open Period Ainf BPlus Fintype RingHom Function Algebra Matrix Amax Fact Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

@[simp]
lemma tau_ne_zero : tau ≠ 0 := by sorry

lemma isUnit_geom_sum {x : Ainf} {m : ℕ} (hx : ¬IsUnit (x - 1)) (hm : ¬p ∣ m) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by sorry

lemma lifting_the_exponent {R : Type*} [CommRing R] {f : Ainf →+* R} (hf : Surjective f)
    (x v : Ainf) {n : ℕ} (hv : ¬IsUnit v) (hvx : v ∣ x - 1)
    (h_dvd : p * f (x - 1) * f v ∣ f (x - 1) ^ p) (hn : n ≠ 0) :
    f (x ^ n - 1) ∣ p ^ padicValNat p n * f (x - 1) := by sorry

namespace Chart

lemma tau_pow_dvd_of_frobEnd_tau_pow_dvd {b : BPlus} {n : ℕ}
    (h_dvd : frobEnd (ainfToBPlus tau) ^ n ∣ frobEnd b) : ainfToBPlus tau ^ n ∣ b := by sorry

lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu := by sorry

lemma associated_smul_E (g : Gp p) : Associated c.E.val (g • c.E.val) := by sorry

lemma associated_teichmuller_pow_p_pow_sub_one (a : ℕ) :
    Associated (WittVector.teichmuller p epsTilt ^ p ^ a - 1)
      (tau * ∏ b ∈ Finset.range (a + 1), (c.frobE b).val) := by sorry

lemma associated_teichmuller_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    Associated (WittVector.teichmuller p epsTilt ^ n - 1)
      (tau * ∏ a ∈ Finset.range (padicValNat p n + 1), (c.frobE a).val) := by sorry

lemma exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : Ainf,
      tau * c.E * (p ^ padicValNat p n + β * c.z) = α * (.teichmuller p epsTilt ^ n - 1) := by sorry

structure IsPeriodMatrix where

  exists_mul_eq_smul_one : ∃ W : Matrix d d BPlus, U * W = (c.E * tau) ^ h • 1

  exists_frob : ∃ F F' : Matrix d d BPlus,
    (∀ i j : d, F i j ∈ c.bicommutant) ∧ F' * F = 1 ∧ U.map frobEnd = v • (U * F)

  exists_gal (g : Gp p) :
    c.FixesThetaZ g → ∃ ρ : Matrix d d Ainf, Matrix.map ρ ainfToBPlus * g • U = U

  extendToBPlus_stable (f : Ainf →ₗ[c.S] Ainf) (y : d → BPlus) :
      (∃ w : d → BPlus, U *ᵥ y = c.E.val ^ h • w) →
      ∃ w : d → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w

lemma E_ne_zero : c.E.val ≠ 0 := by sorry

lemma E_ne_zero' : c.E ≠ 0 := by sorry

lemma frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm {f f' : Ainf →ₗ[c.S] Ainf}
    (h_comm : ∀ a : Ainf, frobEnd (f' a) = f (frobEnd a)) (b : BPlus) :
    frobEnd (c.extendToBPlus f' b) = c.extendToBPlus f (frobEnd b) := by sorry

private noncomputable def frobeniusConj (f : Ainf →ₗ[c.S] Ainf) {ψ : Ainf → Ainf}
    (φ_inj : Injective (frobEnd : Ainf → Ainf)) (hψ : ∀ a : Ainf, frobEnd (ψ a) = a) :
    Ainf →ₗ[c.S] Ainf where
  toFun := ψ ∘ f ∘ frobEnd
  map_add' a₁ a₂ := φ_inj (by simp [hψ])
  map_smul' s a := by
    have h_φ_coe : ((c.φ s : c.S) : Ainf) = frobEnd (s : Ainf) := rfl
    apply φ_inj
    simpa [smul_def, hψ, h_φ_coe] using f.map_smul' (c.φ s) (frobEnd a)

omit [DecidableEq d] in

lemma exists_p_pow_mul_mem_amaxImage {e : Ainf} (he : e ∣ mu) :
    ∃ k : ℕ, ∀ {y w : d → BPlus}, U *ᵥ y = e ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ k * w i ∈ amaxImage := by sorry

variable {c U h v}

lemma exists_mulVec_eq_smul_of_frobEnd {W F F' : Matrix d d BPlus} {x' : d → Ainf}
    {y : d → BPlus} (hW : ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x) (hF' : F' * F = 1)
    (h_frob : ∀ {r : Ainf} {a : d → BPlus}, U *ᵥ a = r • ainfToBPlus ∘ x' →
      F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y) :
    ∃ y' : d → BPlus, U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' := by sorry

omit [DecidableEq d] in

lemma rank_le_card_of_sum_smul_eq_zero_iff {P : Submodule c.S (d → Ainf)}
    (y : P → d → c.bicommutant)
    (h_rel : ∀ {b : Finset P} {a : b → Ainf},
      ∑ j : b, a j • Subtype.val ∘ y j = 0 ↔ ∑ j : b, a j • ((j : P) : d → Ainf) = 0) :
    Module.rank c.S P ≤ card d := by sorry

structure IsPeriodBasis (c : Chart) (U : Matrix d d BPlus) (h : ℕ) (Q : Matrix d d Ainf)
    (Z : Matrix d d BPlus) : Prop where

  det_ne_zero : Q.det ≠ 0

  mem_bicommutant : ∀ i j : d, Z i j ∈ c.bicommutant

  mul_eq : U * Z = c.E.val ^ h • Q.map ainfToBPlus

  exists_mulVec_eq : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x

  dvd_dotProduct : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
    ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x

namespace IsPeriodMatrix

lemma mulVec_injective (hU : c.IsPeriodMatrix U h v) : Injective U.mulVec := by sorry

lemma exists_mulVec_mulVec_eq_smul (hU : c.IsPeriodMatrix U h v) :
    ∃ W : Matrix d d BPlus, ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x := by sorry

lemma exists_pow_mul_mem_amaxImage (hU : c.IsPeriodMatrix U h v) :
    ∃ m : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∀ i : d, p ^ m * w i ∈ amaxImage := by sorry

lemma exists_frobenius_preimage (hU : c.IsPeriodMatrix U h v) {x : d → Ainf} {y w : d → BPlus}
    {f : Ainf →ₗ[c.S] Ainf} (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x)
    (hw : U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w) :
    ∃ (x' : d → Ainf) (y' w' : d → BPlus) (f' : Ainf →ₗ[c.S] Ainf),
      U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' ∧
      U *ᵥ c.extendToBPlus f' ∘ y' = c.E.val ^ h • w' ∧
      ∀ i : d, frobEnd (w' i) = (v * c.E.val ^ h) • w i := by sorry

lemma exists_ainfToBPlus_eq_pow_mul (hU : c.IsPeriodMatrix U h v) :
    ∃ N : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∃ a : d → Ainf, ∀ i : d, ainfToBPlus (a i) = p ^ N * w i := by sorry

lemma exists_spanning_matrix (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus),
      (∀ i j : d, Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      ∀ (x : d → Ainf) (y : d → BPlus),
        (∀ i : d, y i ∈ c.bicommutant) →
        U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
        ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x := by sorry

omit [DecidableEq d] in

private lemma dvd_dotProduct_of_dvd_dotProduct_pow_smul {δ : Ainf} (hδ : ¬(p : Ainf) ∣ δ)
    (l x : d → Ainf) (n : ℕ) (h_dvd : δ ∣ l ⬝ᵥ p ^ n • x) : δ ∣ l ⬝ᵥ x := by sorry

lemma exists_dotProduct_pow_smul_sub_mul_mem_span_pow (hU : c.IsPeriodMatrix U h v)
    {Q : Matrix d d Ainf}
    (hQ : ∀ (x : d → Ainf) (y : d → BPlus),
      (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hl : l ᵥ* Q = δ • g) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ z : Ainf, l ⬝ᵥ p ^ N • x - δ * z ∈ span {(p : Ainf), xi} ^ m := by sorry

lemma dvd_dotProduct_of_spanning (hU : c.IsPeriodMatrix U h v) {Q : Matrix d d Ainf}
    (hQ : ∀ (x : d → Ainf) (y : d → BPlus),
      (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hδ : ¬↑p ∣ δ) (hl : l ᵥ* Q = δ • g) :
    δ ∣ l ⬝ᵥ x := by sorry

lemma exists_basis (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus), c.IsPeriodBasis U h Q Z := by sorry

end IsPeriodMatrix

end Chart

end New.Lift

end PeriodMatrixBasis

namespace New.Lift.Chart

open Period Module Function Algebra Matrix RingHom BdRPlus algebraMap Basis

variable {p : ℕ} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [DecidableEq ι] [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c : Chart}

def _root_.New.Period.HasInvariantColumns (ρ : Representation ℤ_[p] Γ T) (e : Basis ι ℤ_[p] T)
    {B : Type} [CommRing B] [Algebra ℤ_[p] B] [SMul (Gp p) B] (M : Matrix ι ι B) : Prop :=
  ∀ g : Γ, (repMatrix ρ e g).map (algebraMap ℤ_[p] B) * M.map (toGp g • ·) = M

structure IsPeriodMatrixOf (ρ : Representation ℤ_[p] Γ T) (a b : ℕ) (c : Chart)
    (e : Basis ι ℤ_[p] T) (M : Matrix ι ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ) : Prop where

  hasInvariantColumns : HasInvariantColumns ρ e M

  E_mul_tau_mul : c.E * tau * v.val = mu

  isPeriodMatrix : c.IsPeriodMatrix U (a + b) (v ^ a)

  map_eq_smul : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M

noncomputable abbrev _root_.New.Period.matrixAction (m : FrobGal) :
    Matrix ι ι Bmax →+* Matrix ι ι Bmax :=
  (MulSemiringAction.toRingHom FrobGal Bmax m).mapMatrix

noncomputable abbrev _root_.New.Period.frobTwist (n : ℕ) (M : GL ι Bmax) : GL ι Bmax :=
  Units.map (matrixAction (.ofAdd n, 1)).toMonoidHom M

lemma _root_.New.Period.IsCrystalline.exists_hasInvariantColumns (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T) : ∃ M : GL ι Bmax, HasInvariantColumns ρ e M.val := by sorry

section InvariantColumns

variable {e : Basis ι ℤ_[p] T}

lemma _root_.New.Period.HasInvariantColumns.frobTwist {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) (n : ℕ) :
    HasInvariantColumns ρ e (frobTwist n M).val := by sorry

lemma _root_.New.Period.HasInvariantColumns.exists_hodge_frame {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : GL ι BdRPlus) (k : ι → ℤ),
      (∀ g : Γ, Y.val.map (toGp g) = Y.val) ∧
      M.val.map (algebraMap Bmax BdR) * Y.val.map (algebraMap (PadicAlgCl p) BdR) =
        hodgeMatrix W.val k ∧
      HasInvariantColumns ρ e (hodgeMatrix W.val k) := by sorry

lemma _root_.New.Period.HasInvariantColumns.jump_ne_zero {W : GL ι BdRPlus} {k : ι → ℤ}
    (hW : HasInvariantColumns ρ e (hodgeMatrix W.val k)) (i : ι) :
    jump ρ (ofId ℤ_[p] ℂ_[p]) (k i) ≠ 0 := by sorry

lemma _root_.New.Period.mem_hodgeFil_of_mul_eq_hodgeMatrix {B : Matrix ι ι BdR} {k : ι → ℤ}
    {s : ℤ} {P : Matrix ι ι BdRPlus} (Q : GL ι BdRPlus) (hk : ∀ i : ι, s ≤ k i)
    (hB : B * Q.val.map (algebraMap BdRPlus BdR) = hodgeMatrix P k) (i l : ι) :
    B i l ∈ hodgeFil s := by sorry

omit [Fintype ι] [DecidableEq ι] in

lemma exists_map_eq_pow_smul (c : Chart) (B : Matrix ι ι Bmax) (m : ℕ)
    (hB : ∀ (n : ℕ) (i l : ι),
      algebraMap Bmax BdR (((.ofAdd n, 1) : FrobGal) • B i l) ∈ hodgeFil (-m)) :
    ∃ C : Matrix ι ι BPlus, C.map (algebraMap BPlus Bmax) = (c.E * tau) ^ m • B := by sorry

lemma exists_map_eq_pow_smul_of_hasInvariantColumns (c : Chart) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    (∃ U : Matrix ι ι BPlus, U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) ∧
      ∃ U' : Matrix ι ι BPlus, U'.map (algebraMap BPlus Bmax) = (c.E * tau) ^ b • M.inv := by sorry

lemma IsChartOf.exists_mem_bicommutant_of_fixed (hc : IsChartOf c 𝒥.toGp) {b : Bmax}
    (hb : ∀ g : Γ, toGp g • b = b) :
    ∃ s ∈ c.bicommutant, algebraMap BPlus Bmax s = b := by sorry

lemma IsChartOf.exists_transition_matrix (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M N : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val) (hN : HasInvariantColumns ρ e N.val) :
    ∃ X : Matrix ι ι BPlus, (∀ i l : ι, X i l ∈ c.bicommutant) ∧
      X.map (algebraMap BPlus Bmax) = M.val⁻¹ * N.val := by sorry

lemma IsChartOf.exists_mulVec_extendToBPlus_eq_smul (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} {U : Matrix ι ι BPlus}
    (hM : HasInvariantColumns ρ e M.val)
    (hU : U.map (algebraMap BPlus Bmax) = (c.E * tau) ^ a • M.val) {n : ℕ}
    (f : Ainf →ₗ[c.S] Ainf) {y : ι → BPlus}
    (hy : ∃ w : ι → BPlus, U *ᵥ y = c.E.val ^ n • w) :
    ∃ w : ι → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ n • w := by sorry

end InvariantColumns

lemma IsChartOf.exists_isPeriodMatrixOf (hc : IsChartOf c 𝒥.toGp) (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    ∃ (M : GL ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ),
      c.IsPeriodMatrixOf ρ a b e M.val U v := by sorry

end New.Lift.Chart
