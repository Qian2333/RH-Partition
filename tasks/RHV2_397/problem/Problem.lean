import Lib.GaloisRep.Main.Defs
import Lib.LocalGL.Iwahori.HeckeDegrees

open ComplexOrder Finset Module New Pi Polynomial Valued Complex

def New.Patching.HasRootChain (P e : ℂ[X]) (q d : ℂ) (t : ℕ) : Prop :=
  ∃ S : ℂ[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

variable {E : Type _} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {ρ : Rep ℂ (GL (Fin N) (LocField w))} [IsSmoothRep ρ.ρ]
  {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ} {P : ℂ[X]} {t : ℕ → ℂ}

omit [NeZero N] [IsSmoothRep ρ.ρ] in

lemma New.Patching.adjoint_aeval_map_starRingEnd {U U' : End ℂ ρ} (S : Set ρ)
    (adj : ∀ y ∈ S, U y ∈ S ∧ ∀ a : ρ, B (U' a) y = B a (U y)) (G : ℂ[X]) (a : ρ) :
    ∀ y ∈ S, B (aeval U' (G.map (starRingEnd ℂ)) a) y = B a (aeval U G y) := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

private lemma New.Patching.eq_apply_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun _ : Fin N ↦ ϖ⁻¹) (partialHecke ρ.ρ 0 N x) := by sorry

omit [IsSmoothRep ρ.ρ] in

private lemma New.Patching.eq_apply_partialHecke_one_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    x = ρ.ρ (diagGL fun i : Fin N ↦ if i = 0 then 1 else ϖ⁻¹)
      (partialHecke ρ.ρ 1 (N - 1) x) := by sorry

lemma New.Patching.compactMean_apply_inv_partialHecke_one_succ
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {i j : ℕ} (h_sum : 1 + (i + 1 + j) = N) :
    (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori
        (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 1 (i + 1) x)) =
      (w.q ^ j : ℂ) • (compactMean ρ.ρ proIwahori
          (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 (i + 1) x)) -
        partialHecke ρ.ρ 1 i x) := by sorry

omit [IsSmoothRep ρ.ρ] in

lemma New.Patching.apply_inv_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

lemma New.Patching.eq_zero_of_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (h_top : partialHecke ρ.ρ 0 N x = 0) : x = 0 := by sorry

variable (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) in
include hx in

lemma New.Patching.partialHecke_hyperplane_count_dual {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    let a : ρ →ₗ[ℂ] ρ := ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹

    (∀ i j : ℕ, 1 + (i + 1 + j) = N →
      (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 1 (i + 1) x)) =
        (w.q ^ j : ℂ) •
          (compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 0 (i + 1) x)) -
            partialHecke ρ.ρ 1 i x)) ∧

    a (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x ∧

    (partialHecke ρ.ρ 0 N x = 0 → x = 0) := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

lemma New.Patching.aeval_cofactor_eq_zero {U : End ℂ ρ} {y : ρ} {P : ℂ[X]} {q d : ℂ} (hq : 1 < q)
    (aeval_P : aeval U P y = 0)
    (two_roots :
      ∀ {c : ℂ} (F : ℂ[X]), (X - C c) * F = P → P.IsRoot (q * c) → c ≠ 0 → aeval U F y = 0)
    (hd : d ≠ 0) (k : ℕ) (R : ℂ[X]) (hroot : P.IsRoot (q ^ k / d))
    (hP : P = (∏ i ∈ range k, (C d * X - C (q ^ i))) * R) :
    aeval U R y = 0 := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

lemma New.Patching.aeval_conj_eq_zero {U U' : End ℂ ρ} {T : ℕ → ρ} {R : ℂ[X]} {n : ℕ} {a : ℂ}
    {b c : ℕ → ℂ} (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ y z : ρ, B (U' y) z = B y (U z))
    (kills_T : ∀ j : ℕ, aeval U R (T j) = 0) (U'_first : U' (T 0) = a • T n)
    (rec_U' : ∀ i < n, U' (T i.succ) = b i • (c i • U' (T 0) - T i)) :
    aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by sorry

private lemma New.Patching.heckePoly_succ (q m : ℕ) :
    heckePoly q (m + 1) t =
      X * heckePoly q m t + ((-1) ^ (m + 1) * q ^ (m + 1).choose 2 * t (m + 1)) • 1 := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

private lemma New.Patching.aeval_heckePoly_apply (U : End ℂ ρ) (T : ℕ → ρ) {q : ℕ}
    (ht_zero : t 0 • T 0 = T 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ)) (m : ℕ) :
    aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

private lemma New.Patching.exists_mul_eq_sub_eval_and_apply (U U' : End ℂ ρ) (T : ℕ → ρ) {q n : ℕ}
    (q_ne : (q : ℂ) ≠ 0) (ht_last : t n.succ ≠ 0) (T_last : T (n + 1) = 0)
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (aeval_p : ∀ m : ℕ, aeval U (heckePoly q m t) (T 0) = ((-1) ^ m * q ^ m.choose 2 : ℂ) • T m)
    (m : ℕ) (hm : m ≤ n.succ) (c : ℂ) :
    ∃ D : ℂ[X], (X - C c) * D = heckePoly q m t - C ((heckePoly q m t).eval c) ∧
      U' (aeval U (c • D + heckePoly q m t) (T 0)) =
        ((heckePoly q m t).eval (q * c) / q ^ m) • U' (T 0) +
          (q ^ n / q : ℂ) • aeval U D (T 0) := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

private lemma New.Patching.le_norm_sq_of_pairing {U U' : End ℂ ρ} {x z : ρ} {c a : ℂ} {q n : ℕ}
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f) (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (hq : 1 < (q : ℂ))
    (hx_ne : x ≠ 0) (ha : a ≠ 0) (U_z : U z = c • z)
    (U'_z : c • U' z = (a / q ^ (n + 1)) • U' x + (q ^ n / q : ℂ) • z)
    (pair_x : c * B x z * (q ^ (n + 1) - 1) = a * B x x) :
    (q : ℝ) ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2 := by sorry

omit [NeZero N] [IsSmoothRep ρ.ρ] in

lemma New.Patching.chain_lemma_of_adjoint (U U' : End ℂ ρ) (T : ℕ → ρ)
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f)
    (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) (adj' : ∀ a y : ρ, B (U a) y = B a (U' y)) {q n : ℕ}
    (hP_def : P = heckePoly q n.succ t) (hq : 1 < (q : ℂ)) (hT_ne : T 0 ≠ 0)
    (ht_zero : t 0 • T 0 = T 0) (ht_last : t n.succ ≠ 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ))
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (U_last : U (T n) = (q : ℂ) ^ n • t n.succ • T 0) :

    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (q * c) → q ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2) ∧

    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]), P.IsRoot (q ^ k / d) →
      P = (∏ i ∈ range k, (C d * X - C (q ^ i : ℂ))) * R →
      aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by sorry

lemma New.Patching.chain_lemma (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w))
    (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t) (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1)) :

    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (w.q * c) → w.q ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2) ∧

    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]),
      HasRootChain P R w.q d⁻¹ (k + 1) →
      ∀ y ∈ levelSpace ρ.ρ proIwahori,
        B x
          (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
            (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by sorry

lemma New.Patching.le_norm_sq_of_isRoot_of_not_isRoot_mul (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} (hc : P.IsRoot c)
    (hqc : ¬P.IsRoot (w.q * c)) :
    (w.q : ℝ) ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2 := by sorry

lemma New.Patching.isRoot_chain_of_norm (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} {k : ℕ} (hc : P.IsRoot c)
    (h_norm : ‖c‖ ^ 2 * w.q ^ k = w.q ^ N) {i : ℕ} (hi : i < k) :
    P.IsRoot (c * w.q ^ i) := by sorry

lemma New.Patching.pairing_aeval_heckeCoset_eq_zero (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {d : ℂ} (hd : d ≠ 0) {k : ℕ} {R : ℂ[X]}
    (h_chain : HasRootChain P R w.q d⁻¹ (k + 1)) {y : ρ} (hy : y ∈ levelSpace ρ.ρ proIwahori) :
    B x (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
      (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by sorry

