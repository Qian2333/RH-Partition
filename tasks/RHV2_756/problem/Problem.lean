import New.UpperBound.Divisibility.ChainValuation
import New.UpperBound.Objects.CharactersAtLevel

namespace New.Data

variable {P : Parameters} {D : Data P} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

open Fact Finset Real Polynomial SiegelWeil Gf Parameters Kernel

noncomputable def liftLoss (Λ : Finset (FinPlace D.E)) (j : ℕ) : ℝ :=
  D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
    D.lowColumns j σ - D.divisibilityBound p j (placesInducing Λ)

lemma mem_raises_neg_divisibilityBound (D : Data P) (hp_nonsplit : chiK P.d p ≠ 1) (ϑ : D.Twist)
    {j : ℕ} {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1) :
    φ ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.divisibilityBound p j ∅)) := by sorry

open scoped Classical in

noncomputable def markedIndices {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) : Finset n' :=
  if inducedPlace τ ∈ Λ then J (inducedPlace τ) else J (star (inducedPlace τ))

open scoped Classical in

noncomputable def neighborExponent {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (b : n') : ℤ :=
  (if τ ∈ placesInducing Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0) -
    if τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in

noncomputable def neighborCharge {n' : Type} (Λ : Finset (FinPlace D.E))
    (J : FinPlace D.E → Finset n') (τ : D.Φ) (h : ℕ) (b : n') : ℕ :=
  if τ ∈ placesInducing Λ ∧ h = 1 ∧ b ∉ markedIndices Λ J τ ∨
      τ ∈ placesInducingConj Λ ∧ b ∈ markedIndices Λ J τ then 1 else 0

open scoped Classical in

noncomputable def neighborDiagonal (p : ℕ) [Fact p.Prime] {n' : Type} [Fintype n'] [DecidableEq n']
    (Λ : Finset (FinPlace D.E)) (J : FinPlace D.E → Finset n') (l : Λ) : GL n' (LocField l.val) :=
  diagGL fun b : n' ↦ if b ∈ J l then .mk0 p NeZero.out else 1

open scoped Classical in

lemma sum_card_boxes_le {j r : ℕ} (T : WeylIndex (D.X (j + 1)) D.columnCount) (τ : D.Φ)
    {I : Finset (D.X (j + 1))} (hI : #I ≤ r) :
    ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h),
        (#{b : Fin h | (T τ).1 h c b ∈ I} + #{b : Fin h | h.1 = 1 ∧ (T τ).1 h c b ∉ I}) ≤
      (if τ ∈ D.aPlaces then D.a else 0) + r * D.lowColumns j τ := by sorry

lemma IsMarked.neighborCharge_ne_zero_or_partner (hΛ : D.IsMarked Λ) {ι : Type}
    (J : FinPlace D.E → Finset ι) (e : ℕ) (he : e ∈ partnerExponents P.d p) (τ : D.Φ) (h : ℕ)
    (b : ι)
    (h_inducing : τ ∈ placesInducing Λ ∨ h = 1 ∧ P.partner D.towerExp p e τ ∈ placesInducing Λ) :
    neighborCharge Λ J τ 1 b ≠ 0 ∨ neighborCharge Λ J (P.partner D.towerExp p e τ) h b ≠ 0 := by sorry

lemma IsMarked.exists_eq_mul_neighborDiagonal_mul (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {g : (l : Λ) → GL ι (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset ι l.val i) :
    ∃ (J : FinPlace D.E → Finset ι) (a b : (l : Λ) → GL ι (LocField l.val)),
      (∀ l ∈ Λ, #(J l) ≤ D.ceilLogLifts p) ∧
      (∀ l : Λ, a l ∈ localIntGL ι l.val) ∧
      (∀ l : Λ, b l ∈ localIntGL ι l.val) ∧
      g = a * neighborDiagonal p Λ J * b := by sorry

lemma IsMarked.map_ofSplitPlaces_neighborDiagonal (hΛ : D.IsMarked Λ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (J : FinPlace D.E → Finset ι) (τ : D.Φ) :
    (ofSplitPlaces hΛ.star_notMem (neighborDiagonal p Λ J)).val.val.map
        (adeleExtension (weightEmbedding ιₚ τ)) =
      .diagonal fun b : ι ↦ (p : ℂ_[p]) ^ (-neighborExponent Λ J τ b) := by sorry

lemma IsMarked.sum_neighborExponent_mul_lastEntry_eq_zero (hΛ : D.IsMarked Λ) {ι : Type}
    [Fintype ι] (J : FinPlace D.E → Finset ι) (j : ℕ) :
    ∑ τ : D.Φ, (∑ b : ι, neighborExponent Λ J τ b : ℝ) * D.lastEntry (j + 1) τ = 0 := by sorry

lemma IsMarked.sum_neighborExponent_add_neighborCharge_le (hΛ : D.IsMarked Λ) {j r : ℕ}
    {J : FinPlace D.E → Finset (D.X (j + 1))} (hJ : ∀ l ∈ Λ, #(J l) ≤ r)
    (T : WeylIndex (D.X (j + 1)) D.columnCount) :
    ∑ τ : D.Φ, ∑ h : Fin (Fintype.card (D.X (j + 1))), ∑ c : Fin (D.columnCount τ h), ∑ b : Fin h,
      ((neighborExponent Λ J τ ((T τ).1 h c b) : ℝ) +
        neighborCharge Λ J τ h.1 ((T τ).1 h c b)) ≤
    ∑ l ∈ Λ, heckeScalingExponent l + r * ∑ τ ∈ placesInducing Λ, D.lowColumns j τ := by sorry

lemma IsMarked.ω_ofSplitPlaces_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.Twist) {j : ℕ}
    {φ : (D.homX j).finitePart} (hφ : φ.val ∈ standardData (D.homX j) 1)
    {g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val)}
    (hg : ∀ l : Λ, ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g) φ ∈
      (D.liftKernel ϑ j).raises 1 1 (p ^ (∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by sorry

lemma IsMarked.notMem_asIdeal (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ↑ϑ.normQ ∉ l.asIdeal ∧
    D.piM ∉ l.asIdeal ∧
    algebraMap (NumberField.RingOfIntegers P.K) (NumberField.RingOfIntegers D.E) D.piMBar ∉
      l.asIdeal ∧
    ↑D.N ∉ l.asIdeal := by sorry

lemma IsMarked.charUnramifiedAt_rankTwist (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) (j k : ℕ) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) (D.X k)).baseChange.finPart l := by sorry

lemma IsWeakChainDatum.projOn_translateDatum_eq_self (H : IsWeakChainDatum ϑ Ψ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)}
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) :
    Space.projOn (homX j) {l} (D.translateDatum x j).val = (D.translateDatum x j).val := by sorry

lemma IsMarked.norm_baseChange_atUniformizer (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (ϑ : D.TameChar) (e : ℕ) :
    ‖ιₚ ((D.chainChar ϑ e).baseChange.atUniformizer l)‖ = 1 := by sorry

lemma IsMarked.exists_q_eq_sq (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    ∃ h : ℕ, l.q = (p ^ h) ^ 2 ∧ 2 * h ≤ D.f := by sorry

seal Finset.univ in

lemma IsWeakChainDatum.exists_heckePolyOp_lift (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ R : embValRing[X], R.coeff 0 = 1 ∧ ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ U : ℂ, heckePolyOp (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split U
            ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
          R.aeval U • (D.liftKernel ϑ e).lift (D.translateDatum x e)
            (heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split
              (z ^ (D.t + 1) * U) φ) := by sorry

lemma heckePolyOp_mul_apply {l : FinPlace D.E} (hl_split : star l ≠ l) (e : ℕ) (s U : ℂ)
    (φ : D.FormX e) :
    heckePolyOp (algFormRep D.columnCount (D.lastEntry e)) hl_split (s * U) φ =
      ∑ i ∈ range (D.n e + 1), U ^ i • ((-s) ^ i * l.q ^ i.choose 2) •
        heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ := by sorry

lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.n e,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by sorry

omit hp in

lemma pow_mul_pow_choose_two_dvd {h i r : ℕ} (h_le_f : 2 * h ≤ D.f) (hi : i ≤ r) (hr : r ≤ D.t) :
    (p ^ h) ^ ((D.t + 1) * i) * ((p ^ h) ^ 2) ^ i.choose 2 ∣ p ^ (D.f * r * D.t) := by sorry

lemma IsWeakChainDatum.exists_sum_heckeSplit_lift_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e) (n := D.X e)) l,
        (D.liftKernel ϑ e).lift (D.translateDatum x e) φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry (e + 1))) l ∧
        ∀ i ≤ D.ceilLogLifts p,
          ∑ i' ≤ i, (c i i' : ℂ) •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i'
                ((D.liftKernel ϑ e).lift (D.translateDatum x e) φ) =
            (p : ℂ) ^ (D.f * D.ceilLogLifts p * D.t) •
              (D.liftKernel ϑ e).lift (D.translateDatum x e)
                (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by sorry

lemma IsWeakChainDatum.exists_sum_heckeSplit_chain_eq_pow_smul (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) (e : ℕ) :
    ∃ c : ℕ → embValRing, ∀ x ∈ Ψ.support,
      ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
        chain (D.liftKernel ϑ) (D.translateDatum x) e φ ∈
          sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l ∧
        ∑ i ≤ D.ceilLogLifts p, (c i : ℂ) •
            heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i
              (chain (D.liftKernel ϑ) (D.translateDatum x) e φ) =
          (p : ℂ) ^ (e * (D.f * D.ceilLogLifts p * D.t)) •
            chain (D.liftKernel ϑ) (D.translateDatum x) e
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by sorry

omit hp in

lemma mul_le_transferExponent {j : ℕ} (hj : j ≤ D.m) :
    j * (D.f * D.ceilLogLifts p * D.t) ≤ D.transferExponent p := by sorry

lemma IsWeakChainDatum.liftKernel_omega_translateDatum_of_mem_maxCompactAt
    (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    {x : D.Translations} (hx : x ∈ Ψ.support) (j : ℕ) {b : Gf D.E (D.X (j + 1))}
    (hb : b ∈ maxCompactAt (D.X (j + 1)) l) :
    (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j := by sorry

lemma IsWeakChainDatum.exists_hecke_transfer (H : IsWeakChainDatum ϑ Ψ) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (l : FinPlace D.E) (hl : l ∈ Λ) (hl_split : star l ≠ l) (j : ℕ) :
    (∀ x ∈ Ψ.support, ∀ b ∈ maxCompactAt (D.X (j + 1)) l,
      (D.liftKernel ϑ j).ω (1, b) (D.translateDatum x j) = D.translateDatum x j) ∧
    ∃ c : ℕ → ℂ,
      (j < D.m → ∀ i : ℕ, c i ∈ embValRing) ∧
      ∀ x ∈ Ψ.support,
        ∀ φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry 0) (n := D.X 0)) l,
          ∑ i ≤ D.ceilLogLifts p, c i •
              heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
                (chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1) φ) =
            (p : ℂ) ^ D.transferExponent p • chain (D.liftKernel ϑ) (D.translateDatum x) (j + 1)
              (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) hl_split
                (D.ceilLogLifts p) φ) := by sorry

noncomputable abbrev liftTargetRep (ϑ : D.TameChar) (j : ℕ) :
    Representation ℂ (Gf D.E (D.X (j + 1))) (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω.comp (.inr (Gf D.E (D.X j)) (Gf D.E (D.X (j + 1))))

lemma liftKernel_omega_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E}
    (hl_split : star l ≠ l) (i : ℕ) {ψ : (D.homX j).finitePart}
    (hψ_sph : ψ ∈ levelSpace (liftTargetRep ϑ j) (maxCompactAt (D.X (j + 1)) l))
    (a : Gf D.E (D.X j)) {b : Gf D.E (D.X (j + 1))} (hb : b ∈ stdLevel D.E (D.X (j + 1))) :
    (D.liftKernel ϑ j).ω (a, b) (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) =
      heckeSplit (liftTargetRep ϑ j) hl_split i ((D.liftKernel ϑ j).ω (a, b) ψ) := by sorry

lemma liftKernel_lift_heckeSplit (ϑ : D.TameChar) (j : ℕ) {l : FinPlace D.E} (hl_split : star l ≠ l)
    (i : ℕ) (ψ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) φ =
      heckeSplit (algFormRep D.columnCount (D.lastEntry (j + 1))) hl_split i
        ((D.liftKernel ϑ j).lift ψ φ) := by sorry

open scoped Classical in

lemma IsMarked.ω_heckeSplit_mem_raises (hΛ : D.IsMarked Λ) (ϑ : D.TameChar) (j : ℕ) (l : Λ)
    (hl_split : star l.val ≠ l.val) (i : ℕ) {ψ : (D.homX j).finitePart}
    {g : (l' : Λ) → GL (D.X (j + 1)) (LocField l'.val)} {c : ℝ}
    (h_raises : ∀ u ∈ basicDoubleCoset (D.X (j + 1)) l.val i,
      (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem (g * Pi.mulSingle l u)) ψ ∈
        (D.liftKernel ϑ j).raises 1 1 c) :
    (D.liftKernel ϑ j).ω (1, ofSplitPlaces hΛ.star_notMem g)
        (heckeSplit (liftTargetRep ϑ j) hl_split i ψ) ∈
      (D.liftKernel ϑ j).raises 1 1 c := by sorry

open scoped Classical in

lemma IsWeakChainDatum.exists_lift_eq_chain_scaledHeckeOperator (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j : ℕ) {L : List Λ} (hL : L.Nodup) :
    ∃ t : Module.End ℂ (D.homX j).finitePart, ∀ x ∈ Ψ.support,
      let newDatum : (D.homX j).finitePart := t (D.translateDatum x j)
      let k : Kernel (D.X j) (D.X (j + 1)) D.columnCount (D.lastEntry j) (D.lastEntry (j + 1))
          (D.levelX j) (D.homX j).finitePart := D.liftKernel ϑ j
      let C (e : ℕ) : D.FormX 0 →ₗ[ℂ] D.FormX e := chain (D.liftKernel ϑ) (D.translateDatum x) e

      (∀ a : Gf D.E (D.X j), ∀ b ∈ stdLevel D.E (D.X (j + 1)),
        k.ω (a, b) newDatum = t (k.ω (a, b) (D.translateDatum x j))) ∧

      (∀ y : D.SourceForm,
        k.lift newDatum (C j y.val) = C (j + 1) ((L.map hΛ.scaledHeckeOperator).prod y)) ∧

      ∀ g : (l : Λ) → GL (D.X (j + 1)) (LocField l.val), j < D.m →
        (∀ l : Λ,
          if l ∈ L then
            g l = 1
          else
            ∃ i ≤ D.ceilLogLifts p, g l ∈ basicDoubleCoset (D.X (j + 1)) l.val i) →
        k.ω (1, ofSplitPlaces hΛ.star_notMem g) newDatum ∈
          k.raises 1 1
            (p ^ ((L.map fun l : Λ ↦ (D.transferExponent p - heckeScalingExponent l.val : ℝ)).sum +
                ∑ l ∈ Λ, heckeScalingExponent l + liftLoss Λ j)) := by sorry

theorem IsWeakChainDatum.gaugeLe_scaledHeckeOperator_pow (H : IsWeakChainDatum ϑ Ψ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hQ : p.Coprime ϑ.normQ)
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by sorry

end New.Data
