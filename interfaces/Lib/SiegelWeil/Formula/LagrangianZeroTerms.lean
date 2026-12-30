import Lib.Weil.DualPair.MixedModel
import Lib.Weil.Unramified.HeckeTransfer

noncomputable section

section Lagrangians

namespace New.SiegelWeil

open Matrix WeilData Space Splitting ENNReal Fintype Filling Subsingleton New.Core MeasureTheory

variable {E n m n₁ r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {s₁ : n₁ → ℤˣ} (S : Space E n s) {S₁ : Space E n₁ s₁} (T : Space E m t)
  (p : Type) [Fintype p] [DecidableEq p]

abbrev CompleteSplitting : Type := S.Splitting (stdSpace E Empty) p

abbrev splitWeil : G E s × G E t →* 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  pairWeil S T (1 * upsilonU1 ^ (card n / 2)) 1

abbrev Lagrangian : Type :=
  {L : Submodule E (n → E) // ∀ y : n → E, y ∈ L ↔ ∀ x ∈ L, star x ⬝ᵥ S.J *ᵥ y = 0}

variable {S p} (D₁ : S.Splitting S₁ r) {A : Matrix n r E}

lemma homSlice_zero : D₁.homSlice T 0 = (D₁.homSource T).zeroTerm := by sorry

attribute [scoped simp] homSlice_zero

omit [WeilData E] [DecidableEq n] in
@[local simp↓]
lemma forall_colSpan_dot_eq_zero_iff {y : n → E} :
    (∀ x ∈ colSpan A, star x ⬝ᵥ y = 0) ↔ Aᴴ *ᵥ y = 0 := by sorry

lemma exists_mulVec_add_mulVec_of_orthogonal (y : n → E) (hy : D₁.kᴴ *ᵥ S.J *ᵥ y = 0) :
    ∃ (a : r → E) (w : n₁ → E), D₁.k *ᵥ a + D₁.i *ᵥ w = y := by sorry

variable (P : CompleteSplitting S p) (L : Lagrangian S) (γ : U S.J) (x : p → ℕ)

def mixedValue (x : Matrix m p (𝔸 E)) : 𝒮 (S.hom T) →L[ℂ] ℂ :=
  θ ((stdSpace E Empty).hom T) ∘L P.homSlice T x

def CompleteSplitting.lagrangian : Lagrangian S :=
  ⟨colSpan P.k, by simpa [iff_def, forall_and, eq_zero P.i] using
                     exists_mulVec_add_mulVec_of_orthogonal P⟩

omit [WeilData E] in
lemma Lagrangian.eq_of_le {L L' : Lagrangian S} (h_le : L.val ≤ L') : L = L' := by sorry

open Lagrangian CompleteSplitting

lemma Lagrangian.exists_completeSplitting (L : Lagrangian S) :
    ∃ (r : ℕ) (P : CompleteSplitting S (Fin r)), P.lagrangian = L := by sorry

def Lagrangian.completeSplitting :
    {P : Σ r : ℕ, CompleteSplitting S (Fin r) // P.snd.lagrangian = L} :=
  Nonempty.some <| by
    obtain ⟨r, P, hP⟩ := L.exists_completeSplitting
    exact ⟨⟨r, P⟩, hP⟩

abbrev Lagrangian.numPlanes : ℕ := L.completeSplitting.val.fst

abbrev Lagrangian.chosenSplitting : CompleteSplitting S (Fin L.numPlanes) :=
  L.completeSplitting.val.snd

lemma Lagrangian.lagrangian_chosenSplitting (L : Lagrangian S) :
    L.chosenSplitting.lagrangian = L := by sorry

def Lagrangian.zeroTerm : 𝒮 (S.hom T) →L[ℂ] ℂ := mixedValue T L.chosenSplitting 0

lemma zeroTerm_lagrangian_eq_theta (f : 𝒮 (S.hom T)) :
    P.lagrangian.zeroTerm T f = θ ((stdSpace E Empty).hom T) ((P.homSource T).zeroTerm f) := by sorry

def isometrySplitting : S.Splitting S Empty := by
  use 0, 0, γ <;> simp [↓← mem_U, ← ext_iff]

lemma zeroTerm_isometrySplitting (f : 𝒮 (S.hom T)) :
    ((isometrySplitting γ).homSource T).zeroTerm f = splitWeil S T (S.ratEmbed γ⁻¹, 1) f := by sorry

lemma zeroTerm_lagrangian_isometrySplitting_comp (f : 𝒮 (S.hom T)) :
    (lagrangian ((isometrySplitting γ).comp P)).zeroTerm T f =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed γ⁻¹, 1) f) := by sorry

lemma exists_isometry_orthogonal (hA : HasLeftInv A) (h_isotropic : Aᴴ * S.J * A = 0) :
    ∃ γ : U S.J, Aᴴ * S.J * (γ.val.val * P.k) = 0 := by sorry

lemma mem_comap_iff_forall_dot_eq_zero {L : Lagrangian S} (hL : colSpan D₁.k ≤ L) (y : n₁ → E) :
    y ∈ L.val.comap D₁.i.mulVecLin ↔
      ∀ x ∈ L.val.comap D₁.i.mulVecLin, star x ⬝ᵥ S₁.J *ᵥ y = 0 := by sorry

lemma exists_lagrangian_equiv_containing :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // colSpan D₁.k ≤ L},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by sorry

lemma mixedValue_splitWeil_levi (a : GL p (𝔸 E)) (h : G E t) (x : Matrix m p (𝔸 E))
    (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (P.levi (a, 1), h) f) =
      (((AutChar.spaceChar 1 (card m)).val a.det : ℂ)⁻¹ * √(ideleAbs a.det) ^ card m) *
        mixedValue T P (h⁻¹.adeleMatrix * x * a.val) f := by sorry

lemma mixedValue_splitWeil (h : G E t) (x : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    mixedValue T P x (splitWeil S T (1, h) f) = mixedValue T P (h⁻¹.adeleMatrix * x) f := by sorry

lemma hasSum_mixedValue_theta_splitWeil (h : G E t) (f : 𝒮 (S.hom T)) :
    HasSum (fun ξ : Matrix m p E ↦ mixedValue T P (h⁻¹.adeleMatrix * (T.x⁻¹.val * ξ.map toAdele)) f)
      (θ (S.hom T) (splitWeil S T (1, h) f)) := by sorry

def normalisedTorus : 𝒮 (S.hom T) →L[ℂ] 𝒮 (S.hom T) :=
  (((2 ^ Core.numInfPlaces E) ^ ∑ i : p, x i) ^ card m : ℂ)⁻¹ •
    splitWeil S T (P.levi (dyadicDiag (x ·), 1), 1)

@[simp]
lemma normalisedTorus_zero : normalisedTorus T P 0 = 1 := by sorry

lemma norm_mixedValue_normalisedTorus (y : Matrix m p (𝔸 E)) (f : 𝒮 (S.hom T)) :
    ‖mixedValue T P y (normalisedTorus T P x f)‖ =
      ‖mixedValue T P (y * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val) f‖ := by sorry

lemma theta_normalisedTorus_le (hm : 2 * card p < card m) :
    ∃ N : G E t → ℝ≥0∞,
      Measurable N ∧
      ∫⁻ h : G E t, N h ∂T.quotMeasure ≠ ⊤ ∧
      ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
        ‖θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ N h * ‖f‖ₑ := by sorry

end New.SiegelWeil

end Lagrangians

namespace New.SiegelWeil

open Matrix Fintype Space Splitting New.Core Real ContinuousLinearMap G Subsingleton

variable {E n m p r : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {P : CompleteSplitting S p}
  (P' : CompleteSplitting S r)

lemma norm_zeroTerm_parabolic_mul {g : G E s} {a : GL p (𝔸 E)} (hk : P.ActsOnFrame g a.val)
    (g' : G E s) (f : 𝒮 (S.hom T)) :
    ‖P.lagrangian.zeroTerm T (splitWeil S T (g * g', 1) f)‖ =
      √(ideleAbs a.det) ^ card m * ‖P.lagrangian.zeroTerm T (splitWeil S T (g', 1) f)‖ := by sorry

lemma _root_.New.Space.Splitting.exists_slice_omega_vacElem_of_isEmpty {n₀ : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] {s₀ : n₀ → ℤˣ} {V : Space E n s} {V₀ : Space E n₀ s₀}
    (D : V.Splitting V₀ p) (g : G E s) :
    ∃ (c : ℂ) (z : Matrix p p (𝔸 E)) (γ : GL p (𝔸 E)),
      c ≠ 0 ∧
      zᴴ = z ∧
      ∀ x : p → 𝔸 E, D.slice x (V.ω g V.vacElem) =
        (c * stdAddChar E (-(toAdele (2⁻¹ : E) * star x ⬝ᵥ z *ᵥ x)) *
          ‖vacuumFn (γ.valᴴ *ᵥ x)‖ ^ 2) • V₀.vacElem := by sorry

variable (T P)

lemma norm_zeroTerm_vacElem_pos (g : G E s) :
    0 < ‖P.lagrangian.zeroTerm T (splitWeil S T (g, 1) (vacElem (S.hom T)))‖ := by sorry

lemma exists_ideleAbs_le_of_isCompact {F : Type} [Field F] [CMType F] [WeilData F] {C : Set (𝔸 F)}
    (hC : IsCompact C) : ∃ R : ℝ, ∀ d : (𝔸 F)ˣ, d.val ∈ C → ideleAbs d ≤ R := by sorry

lemma exists_zeroTerm_normalisedTorus_le {K : Set (G E s)} (Z : Matrix r n (𝔸 E))
    (hZ : Z * P'.kAdelic = 1) (hK : IsCompact K) :
    ∃ R : NNReal, ∀ g ∈ K, ∀ x u : p → ℕ,
      Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ x i : GL p (𝔸 E)).val =
        Z * g.adeleMatrix * P.kAdelic * (dyadicDiag fun i : p ↦ u i : GL p (𝔸 E)).val →
      ∀ f : 𝒮 (S.hom T),
        ‖P'.lagrangian.zeroTerm T (splitWeil S T (g, 1) (normalisedTorus T P x f))‖ ≤
          R * ‖f‖ * ((2 ^ Core.numInfPlaces E) ^ (∑ i : p, u i - ∑ i : p, x i : ℤ)) ^ card m := by sorry

end New.SiegelWeil

section CuspidalVanishing

open Finset Matrix Real Fintype ComplexOrder New WeilData Space Splitting AutChar HeckeChar
  SiegelWeil.Lagrangian G Complex

lemma New.SiegelWeil.prod_mul_prod_lt_prod_one_add_pow {x : ℝ} (hx : 1 < x) {p k : ℕ} (hp : 0 < p)
    (hk : 0 < k) :
    (∏ j ∈ range k, (1 + (x * x) ^ j * x ^ (2 * p))) *
        ∏ j ∈ range (2 * p), (1 + (x * x) ^ j * x ^ k) <
      ∏ j ∈ range (2 * p + k), (1 + (x * x) ^ j) := by sorry

section SplitPlace

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t} {w : FinPlace E}

def New.SiegelWeil.transferWeight (p k N : ℕ) (U : Submodule (ResField w) (n → ResField w)) : ℂ :=
  qPochhammer w.q k (-√w.q ^ (2 * p)) *
    heckePolyCoeff (-(w.q ^ k * √w.q ^ (2 * p) / ((υ.atUniformizer w ^ N)⁻¹ * √w.q ^ N))) U

def New.SiegelWeil.transferPoint (s : n → ℤˣ) (hw : w.IsSplit)
    (U : Submodule (ResField w) (n → ResField w)) : G E s :=
  (1, ofSplitPlace hw (basicCosetRep U)⁻¹)

lemma New.SiegelWeil.norm_qPochhammer_mul_norm_eq_norm_sum {p k : ℕ}
    (hn : Fintype.card n = 2 * p) (hk : Fintype.card m = 2 * p + k) (hw : w.IsSplit)
    {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn {w} f = f) {Λ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hΛ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), Λ (splitWeil S T (1, h) f) = Λ f) (g : G E s) :
    ‖qPochhammer w.q (Fintype.card m) (-1)‖ * ‖Λ (splitWeil S T (g, 1) f)‖ =
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        Λ (splitWeil S T (g * transferPoint s hw U, 1) f)‖ := by sorry

lemma New.SiegelWeil.norm_qPochhammer_neg (q k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖qPochhammer q k (-x)‖ = ∏ j ∈ range k, (1 + (q : ℝ) ^ j * x) := by sorry

omit [Fintype n] [DecidableEq n] in

lemma New.SiegelWeil.norm_transferWeight (p k : ℕ) (U : Submodule (ResField w) (n → ResField w)) :
    ‖transferWeight p k (2 * p + k) U‖ =
      (∏ j ∈ range k, (1 + (w.q : ℝ) ^ j * √w.q ^ (2 * p))) *
        ((√w.q ^ k) ^ Module.finrank (ResField w) U *
          (w.q : ℝ) ^ (Module.finrank (ResField w) U).choose 2) := by sorry

omit [DecidableEq n] in

lemma New.SiegelWeil.sum_norm_transferWeight_lt {p k N : ℕ} (hn : Fintype.card n = 2 * p)
    (hN : N = 2 * p + k) (hp : 0 < p) (hk : 0 < k) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k N U‖ <
      ‖qPochhammer w.q N (-1)‖ := by sorry

lemma New.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul {n₀ q : Type} [Fintype n₀]
    [DecidableEq n₀] [IsEmpty n₀] [Fintype q] [DecidableEq q] {s₀ : n₀ → ℤˣ} {V : Space E n s}
    {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ q) {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (g : G E s) (f : 𝒮 V) :
    ∃ v : 𝒮 V₀, ∀ (Ψ : (n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ], 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ D.zeroTerm (V.ω g (V.schrodingerOp A Ψ f)) = (r : ℂ) • v := by sorry

lemma New.SiegelWeil.exists_zeroTerm_transferPoint_eq (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∃ (v : ℂ) (r : Submodule (ResField w) (n → ResField w) → ℝ),
      ∀ U : Submodule (ResField w) (n → ResField w), 0 ≤ r U ∧
        (υ.atUniformizer w ^ Fintype.card m) ^ Module.finrank (ResField w) U *
          L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T))) =
        r U * v := by sorry

lemma New.SiegelWeil.sum_norm_mul_norm_zeroTerm_le (p k : ℕ) (hw : w.IsSplit) (L : Lagrangian S)
    (g : G E s) :
    ∑ U : Submodule (ResField w) (n → ResField w), ‖transferWeight p k (Fintype.card m) U‖ *
        ‖L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ ≤
      ‖∑ U : Submodule (ResField w) (n → ResField w), transferWeight p k (Fintype.card m) U *
        L.zeroTerm T (splitWeil S T (g * transferPoint s hw U, 1) (vacElem (S.hom T)))‖ := by sorry

end SplitPlace

lemma New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm {E n m : Type} {p : ℕ} [Field E] [CMType E]
    {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {S : Space E n s} {T : Space E m t} [Nonempty n]
    (hn : Fintype.card n = 2 * p) (hm : 2 * p < Fintype.card m) {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (hℓ : ∀ (h : G E t) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (1, h) f) = ℓ f)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_bound : ∀ f : 𝒮 (S.hom T), BddAbove (Set.range fun g : G E s ↦
      ‖ℓ (splitWeil S T (g, 1) f)‖ -
        ∑' L : Lagrangian S, ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖))
    {f : 𝒮 (S.hom T)} : ℓ f = 0 := by sorry

end CuspidalVanishing

end
