import Lib.SiegelWeil.RallisInner.SharpData
import Lib.Weil.CompactLift.DefiniteThetaLift

lemma New.eval_heckePoly {E n : Type*} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (t : ℕ → ℂ) {x : ℂ} (hx_ne : x ≠ 0) :
    (heckePoly w.q (Fintype.card n) t).eval x = x ^ Fintype.card n * heckePolyEval n w t x⁻¹ := by sorry

namespace New

open NumberField Space SiegelWeil Fintype

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

open Matrix Algebra Valued G Gf Polynomial AutChar Set Filter

private lemma mem_inf_stabilizer_of_integral {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)} {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    {x : Matrix m n (𝔸f E)} (hx_int : ∀ (i : m) (j : n), x i j ∈ Ô E) (hx_iso : xᴴ * x = 0)
    {B : Finset (FinPlace E)} (hB_off : stdLevel E n ⊓ trivialOn n (B : Set (FinPlace E)) ≤ H)
    {N : ℕ} (hN : N ≠ 0) (hN_cong : (principalLevel n (N : 𝓞 E) : Set (Gf E n)) ⊆ H.carrier)
    (z : 𝔸f E) (hz : z = (N : E)⁻¹ • idem (SetLike.coe B).conjClosure)
    {g : Gf E n} {D : Matrix n n (𝔸f E)} (hD : (g.val.val)⁻¹ = D + 1) (hg : g ∈ stdLevel E n)
    (hzD : ∀ i j : n, z * D i j ∈ Ô E) :
    g ∈ H ⊓ (MulAction.stabilizer _
      (finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
        (vacElem ((stdSpace E n).hom (stdSpace E m))) :
        𝒮 ((stdSpace E n).hom (stdSpace E m)))).comap
        ((pairWeil (stdSpace E n) (stdSpace E m) 1 b).comp
          (.prod (.inr (GInf E 1) (Gf E n)) 1)).toHomUnits := by sorry

omit [WeilData E] in

private lemma mem_Ô_of_mul_add_sum_mem_Ô {z : 𝔸f E} {g : Gf E n}
    (hg : g ∈ localLevel n {w : FinPlace E | 1 < v (z w)}ᶜ) {D : Matrix n n (𝔸f E)}
    (hD_def : D = g⁻¹.val.val - 1) {u : n → n → 𝔸f E} (hu : ∀ p k : n, u p k ∈ Ô E)
    (h_int : ∀ p j : n, z * D p j + ∑ k : n, u p k * D k j ∈ Ô E) (i j : n) : D i j ∈ Ô E := by sorry

private lemma weilMatrixCoeff_finHeisenbergOp_eq_zero {m : Type} [Fintype m] [DecidableEq m]
    {b : AutChar E} {x : Matrix m n (𝔸f E)} {ρ : n ↪ m} (hρ : ∀ i : n, x (ρ i) = Pi.single i 1)
    {z : 𝔸f E} {g : Gf E n} (hg : g ∈ localLevel n {w : FinPlace E | 1 < v (z w)}ᶜ)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E m))}
    (hF_def : F = finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
      (vacElem ((stdSpace E n).hom (stdSpace E m))))
    {D : Matrix n n (𝔸f E)} (hD_def : D = g⁻¹.val.val - 1)
    (hg_not : ¬(g ∈ stdLevel E n ∧ ∀ i j : n, z * D i j ∈ Ô E)) :
    weilMatrixCoeff b F F g = 0 := by sorry

lemma exists_isSharp_of_two_mul_card_le {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)}
    (hH : IsOpen H.carrier) {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    (h_rank : 2 * card n ≤ card m) :
    ∃ S : Set (FinPlace E),
      (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S) ∧
      ∃ F : 𝒮 ((stdSpace E n).hom (stdSpace E m)), ∃ J ≤ H, ∃ mass : ℂ,
        IsSharp (S := stdSpace E n) (T := stdSpace E m) b S F J mass := by sorry

omit [WeilData E] [DecidableEq n] in

private lemma scaleRoots_heckePoly_eq (w : FinPlace E) {s : ℕ} {t t' : ℕ → ℂ} {μ ν a : ℂ}
    (θ : Fin s → ℂ)
    (h_deg : (heckePoly w.q (card (Fin (card n + s))) t').natDegree = card (Fin (card n + s)))
    (h_eigval : ∀ X : ℂ, heckePolyEval (Fin (card n + s)) w t' X =
      heckePolyEval n w t (μ * X) * qPochhammer w.q s (ν * X))
    (h_scale : μ * a = 1) (h_root : ∀ l : Fin s, θ l = w.q ^ (l : ℕ) * ν * a) :
    (heckePoly w.q (card (Fin (card n + s))) t').scaleRoots a =
      heckePoly w.q (card n) t * ∏ l : Fin s, (X - C (θ l)) := by sorry

omit [WeilData E] [DecidableEq n] in

private lemma paramsCorrespond_of_isHCParam {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e c : InfinitePlace E → ℤ} {s : ℕ} (hc : c ≤ e)
    (hκ : κ' = fun (v : InfinitePlace E) (h : ℕ) ↦
      if h < card n then κ v h else if h = card n then (e v - c v).toNat else 0)
    (hs : card n < s) {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → Fin (card n + s) → ℤ}
    (hl : IsHCParam (n := n) κ e l) (hl' : IsHCParam (n := Fin (card n + s)) κ' 0 l') :
    ParamsCorrespond 0 c l l' 1 1 := by sorry

omit [DecidableEq n] in

private lemma frobValue_div_mul_heckeCoeff_eq_one {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) (s : ℕ) (w : FinPlace E) :
    w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w *
      heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w = 1 := by sorry

omit [DecidableEq n] in

private lemma heckeCoeff_toAlgebraic_eq {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) {s : ℕ} (w : FinPlace E) (l : Fin s) :
    heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w =
      w.q ^ (l : ℕ) * frobValue 1 n w * heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w := by sorry

private lemma toAlgForm_formLift_ne_zero {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e c : InfinitePlace E → ℤ} {s : ℕ} {b : AutChar E} (hb : b.HasWeight c 1)
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → Fin (card n + s) → ℤ}
    (hl : IsHCParam (n := n) κ e l) (hl' : IsHCParam (n := Fin (card n + s)) κ' 0 l')
    {v : Fock.fockSpace (realSigns E (homSigns 1 1))}
    (h_edge : IsEdge (realPairWeil 0 c) (typeKernel l 1) (typeKernel l' 1) v)
    (h_rank : 2 * card n < card (Fin (card n + s)))
    {S : Set (FinPlace E)} {Ψ : 𝒮 ((stdSpace E n).hom (stdSpace E (Fin (card n + s))))}
    {J : Subgroup (Gf E n)} {mass : ℂ} (h_sharp : IsSharp b S Ψ J mass)
    {y : (stdSpace E n).Form (typeKernel l 1)}
    (hJ : J ≤ rightStabilizer (toAlgForm (stdSpace E n) hl y).val)
    (hy_ne : (toAlgForm (stdSpace E n) hl y).val ≠ 0) :
    (toAlgForm (stdSpace E (Fin (card n + s))) hl'
      (formLift (pairThetaKer (stdSpace E n) (stdSpace E (Fin (card n + s))) 1 b)
        (typeKernel l 1) (typeKernel l' 1) (integrated _ v Ψ) y)).val ≠ 0 := by sorry

omit [DecidableEq n] in

private lemma exists_hasHeckePolyAt_scaleRoots_eq {κ' : InfinitePlace E → ℕ → ℕ} {s : ℕ}
    {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1) {w : FinPlace E}
    (hw : star w ≠ w) {t : ℕ → ℂ}
    {F : Gf E (Fin (card n + s)) → WeylIndex (Fin (card n + s)) κ' → ℂ} (hF_ne : F ≠ 0)
    (hF_sph : HasHeckePolynomial
      (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) hw
      (fun X : ℂ ↦ qPochhammer w.q s (frobValue 1 n w * X) *
        heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X))
      F) :
    ∃ Q : ℂ[X],
      HasHeckePolyAt F w hw Q ∧
      Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w) =
        heckePoly w.q (card n) t *
          ∏ l : Fin s, (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)) := by sorry

lemma exists_theta_lift_heckePoly [Nonempty n] {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e : InfinitePlace E → ℤ} {s : ℕ} {c : InfinitePlace E → ℤ} {b : AutChar E}
    (hb : b.HasWeight c 1) (hc : c ≤ e)
    (hκ : κ' = fun (v : InfinitePlace E) (h : ℕ) ↦
      if h < card n then κ v h else if h = card n then (e v - c v).toNat else 0)
    (f : AlgForm n κ e) (hf_ne : f.val ≠ 0) (hs : card n < s) :
    ∃ F ∈ (stdSpace E (Fin (card n + s))).forms (κ', 0),
      F ≠ 0 ∧
      ∀ {w : FinPlace E},
        f.val ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) w →
        F ∈ sphericalAt
          (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) w ∧
        ∀ {hw : star w ≠ w} {P : ℂ[X]},
          HasHeckePolyAt f.val w hw P →
          ∃ Q : ℂ[X],
            HasHeckePolyAt F w hw Q ∧
            Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w) =
              P * ∏ l : Fin s,
                (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)) := by sorry

end New
