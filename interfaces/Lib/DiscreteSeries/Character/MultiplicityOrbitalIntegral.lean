import Lib.DiscreteSeries.Character.WeylCharacterFormula
import Lib.DiscreteSeries.Rigidity.KernelFixes

namespace New.Orbital

open Matrix MeasureTheory Finset ComplexConjugate DiscreteSeries InnerProductSpace GlModule
  Norms.L2Operator HCParam

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {A : ℕ} {l ν : HCParam (n := n) ε}

lemma integral_mul_conj_kTypeChar {f : maxCompactU ε → ℂ} (hf : Continuous f := by fun_prop) :
    ∫ k : maxCompactU ε, f k * conj (ν.kTypeChar k) ∂haarK ε =
      ∫ y : maxCompactU ε, (∫ k : maxCompactU ε,
        conj (weightMinors ν k.val) * f (y * k * y⁻¹) ∂haarK ε) / ν.kTypeNormSq ∂haarK ε := by sorry

lemma integral_conj_kTypeChar :
    ∫ k : maxCompactU ε, 1 * conj (ν.kTypeChar k) ∂haarK ε = if ν = 0 then 1 else 0 := by sorry

lemma mean_coefficient_lowering [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε)
    (y : l.DsModule) {a c : n} (hε : ε a = ε c) (hl : l c ≤ l a) :
    φ (hg.toL2 (l.dsAction.E c a y)) = (if c = a then (ν c : ℂ) else 0) * φ (hg.toL2 y) := by sorry

lemma exists_isKHighest_inner_eq_mean_coefficient [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s)
    {x : USign ε} {φ : (USign ε →₂[volume] ℂ) →L[ℂ] ℂ}
    (hφ : ∀ w : Lp ℂ 2 volume, φ w = ∫ k : maxCompactU ε, conj (weightMinors ν k) *
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 x (rightRegularL2 k w)⟫_ℂ ∂haarK ε) :
    ∃ v ∈ l.dsAction.filtration ε l.dsGenerator s, l.IsKHighest l.dsAction ν v ∧
      ∀ t : ℕ, ∀ y ∈ l.dsAction.filtration ε l.dsGenerator t, φ (hg.toL2 y) = ⟪v, y⟫_ℂ := by sorry

lemma mean_coefficient_eq_sum_norm_sq [Nonempty n] [hg : l.HasLargeGap A]
    (hν : IsKDominant ε (-l) ν) {s : ℕ}
    (hs : (l.casimirKValue ν - l.casimirKValue l.lowestKType : ℝ) ≤ s) {V : Submodule ℂ l.DsModule}
    (hV : ∀ v : DsModule (l := l),
      v ∈ V ↔ l.IsKHighest l.dsAction ν v ∧ v ∈ l.dsAction.filtration ε l.dsGenerator s)
    {I : Type*} [Fintype I] (b : OrthonormalBasis I ℂ V) (x : USign ε) :
    (ν.kTypeNormSq : ℂ)⁻¹ *
        ∫ k : maxCompactU ε, conj (weightMinors ν k) * l.dsCoeff (x * k.val * x⁻¹ :) ∂haarK ε =
      ∑ i : I, (b i).val.val.val x * conj ((b i).val.val.val x) := by sorry

lemma exists_kType_multiplicity [Nonempty n] [hg : l.HasLargeGap A] (hν : IsKDominant ε (-l) ν) :
    let R (g : USign ε) :=
      ∫ k : maxCompactU ε, l.dsCoeff (g⁻¹ * k * g :) * conj (ν.kTypeChar k) ∂haarK ε
    Integrable R ∧ ∃ m : ℕ, l.formalDegree * ∫ g : USign ε, R g = m ∧
      (ν = l.lowestKType → m = 1) ∧ (m ≠ 0 → ν - l.lowestKType ∈ l.rootCone) := by sorry

end New.Orbital

section OrbitalLaurent

open Matrix MeasureTheory Finset AddMonoidAlgebra Equiv ConjAct InnerProductSpace ContinuousMap
  CStarRing Norms.L2Operator Fintype Metric Int

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (l : New.HCParam ε)

def New.Orbital.IsConeSeriesMultiple (a : n → ℤ) (D P : ℂ[n → ℤ]) : Prop :=
  ∃ t : (n → ℤ) → ℂ,
    (∀ γ : n → ℤ, P.coeff γ = D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * t (-β + γ)) ∧
    t a = 1 ∧
    ∀ γ : n → ℤ, t γ ≠ 0 → ∃ μ : n → ℤ, (alternant ε μ).coeff γ ≠ 0 ∧ μ - a ∈ l.rootCone

lemma New.Orbital.sq_norm_mul_norm_prod_sub_le [Nonempty n] (u : USign ε) (t : n → Circle) :
    (‖u.val.val‖ / 2) ^ 2 * ‖∏ p ∈ oppositePairs ε, (t p.1 - t p.2 : ℂ)‖ ≤
      (2 * ‖(u⁻¹ * diagTorus ε t * u).val.val‖) ^ #(oppositePairs ε) := by sorry

lemma New.Orbital.integrable_mul_dsCoeff_conj [Nonempty n] (hg : l.HasLargeGap (10 * card n ^ 5))
    {d : C(maxCompactU ε, ℂ)} (hd : ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)))
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :)) :
    Integrable fun g : USign ε ↦ d * ψ g := by sorry

lemma New.Orbital.finite_support_inner_of_int {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) {x : H}
    (h_int : ∀ i : ι, ∃ z : ℤ, ⟪v i, x⟫_ℂ = z) :
    (Function.support fun i : ι ↦ ⟪v i, x⟫_ℂ).Finite := by sorry

lemma New.Orbital.kTypeChar_mul_mul_inv (ν : n → ℤ) (y k : maxCompactU ε) :
    (toHCParam ε ν).kTypeChar (y * k * y⁻¹) = (toHCParam ε ν).kTypeChar k := by sorry

lemma New.Orbital.exists_alternant_eq_rootProd_mul {γ ν : n → ℤ} {s : ℤ} (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν)
    (hs : ∀ t : (n → ℤ) → ℂ, IsWeylAntisymm ε t → t γ = s * t (ν + l.lowerCount Eq)) :
    ∃ P : ℂ[n → ℤ], (∀ (y : maxCompactU ε) (x : n → Circle),
        s * (toHCParam ε ν).kTypeChar (y * diagTorusK x * y⁻¹) = torusEval x P) ∧
      alternant ε γ = l.rootProd Eq * P := by sorry

lemma New.Orbital.mem_closure_of_conj_eq {h : C(maxCompactU ε, ℂ)} {S : Set C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x))
    (hS : ∀ p : ℂ[n → ℤ], ∃ f ∈ S, ∀ (y : maxCompactU ε) (x : n → Circle),
      f (y * diagTorusK x * y⁻¹) = ∑ w : {w : Perm n // ε ∘ w = ε},
        (card {w : Perm n // ε ∘ w = ε} : ℝ)⁻¹ • torusEval (x ∘ w.val) p) :
    h ∈ closure S := by sorry

structure New.Orbital.IsWeylFamily (X : (n → ℤ) → C(maxCompactU ε, ℂ))
    (Y : (n → ℤ) → ℂ[n → ℤ]) : Prop where

  apply_conj (γ : n → ℤ) (y : maxCompactU ε) (x : n → Circle) :
    X γ (y * diagTorusK x * y⁻¹) = torusEval x (Y γ)

  alternant_eq (γ : n → ℤ) : alternant ε γ = l.rootProd Eq * Y γ

namespace New.Orbital.IsWeylFamily

variable {l : New.HCParam ε} {X : (n → ℤ) → C(maxCompactU ε, ℂ)} {Y : (n → ℤ) → ℂ[n → ℤ]}

lemma torusEval_rootProd_mul (hXY : IsWeylFamily l X Y) (p : ℂ[n → ℤ]) (x : n → Circle) :
    torusEval x (l.rootProd Eq * Finsupp.linearCombination ℂ Y p.coeff) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p := by sorry

lemma linearCombination_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective) {p q : ℂ[n → ℤ]}
    (hpq : ∀ x : n → Circle, ∑ w : {w : Perm n // ε ∘ w = ε}, w.val.sign * torusEval (x ∘ w.val) p =
      torusEval x (l.rootProd Eq * q))
    (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X p.coeff (y * diagTorusK x * y⁻¹) = torusEval x q := by sorry

lemma linearCombination_rootProd_mul_apply_conj (hXY : IsWeylFamily l X Y) (hl : l.Injective)
    (p : ℂ[n → ℤ]) (y : maxCompactU ε) (x : n → Circle) :
    Finsupp.linearCombination ℂ X (l.rootProd Eq * p).coeff (y * diagTorusK x * y⁻¹) =
      ∑ w : {w : Perm n // ε ∘ w = ε}, torusEval (x ∘ w.val) p := by sorry

lemma exists_apply_conj_eq (hXY : IsWeylFamily l X Y) (hl : l.Injective) {D : ℂ[n → ℤ]}
    (hD : ∀ w : Perm n, ε ∘ w = ε → ∀ x : n → Circle, torusEval (x ∘ w) D = torusEval x D) :
    ∃ d : C(maxCompactU ε, ℂ), ∀ (y : maxCompactU ε) (x : n → Circle),
      d (y * diagTorusK x * y⁻¹) = torusEval x D := by sorry

lemma inner_toLp_mul (hXY : IsWeylFamily l X Y) (hl : l.Injective) {d : C(maxCompactU ε, ℂ)}
    {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    (γ : n → ℤ) (f : C(maxCompactU ε, ℂ)) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X γ), toLp (E := ℂ) 2 (haarK ε) ℂ (d * f)⟫_ℂ =
      D.coeff.sum fun (β : n → ℤ) (a : ℂ) ↦
        a * ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (X (-β + γ)), toLp (E := ℂ) 2 (haarK ε) ℂ f⟫_ℂ := by sorry

lemma eq_linearCombination (hXY : IsWeylFamily l X Y) (hl : l.Injective) {ι : Type*}
    {e : ι → C(maxCompactU ε, ℂ)} (he : Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘ e))
    (hX : ∀ γ : n → ℤ, X γ ∈ Submodule.span ℂ (Set.range e)) {h : C(maxCompactU ε, ℂ)}
    (h_class : ∀ (y : maxCompactU ε) (x : n → Circle),
      h (y * diagTorusK x * y⁻¹) = h (diagTorusK x)) {a : ι →₀ ℂ}
    (ha : ∀ i : ι, a i = ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (e i), toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ) :
    h = Finsupp.linearCombination ℂ e a := by sorry

lemma torusEval_linearCombination_alternant (hXY : IsWeylFamily l X Y) {ι : Type*}
    (μ : ι → n → ℤ) (a : ι →₀ ℂ) (y : maxCompactU ε) (x : n → Circle) :
    torusEval x (Finsupp.linearCombination ℂ (fun i : ι ↦ alternant ε (μ i)) a) =
      torusEval x (l.rootProd Eq) *
        Finsupp.linearCombination ℂ (fun i : ι ↦ X (μ i)) a (y * diagTorusK x * y⁻¹) := by sorry

end New.Orbital.IsWeylFamily

structure New.Orbital.IsStraightening (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) : Prop where

  isKDominant (γ : n → ℤ) : IsKDominant ε (-l) (ν γ)

  apply_eq (γ : n → ℤ) (t : (n → ℤ) → ℂ) (ht : IsWeylAntisymm ε t) :
    t γ = s γ * t (ν γ + l.lowerCount Eq)

noncomputable def New.Orbital.virtualChar (ε : n → ℤˣ) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ)
    (γ : n → ℤ) : C(maxCompactU ε, ℂ) :=
  (s γ : ℂ) • (toHCParam ε (ν γ)).kTypeChar

namespace New.Orbital.IsStraightening

variable {l : New.HCParam ε} {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}

lemma coeff_alternant (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) (γ : n → ℤ) :
    (alternant ε (μ + l.lowerCount Eq)).coeff γ = s γ * if ν γ = μ then 1 else 0 := by sorry

lemma apply_add_lowerCount (hs : IsStraightening l s ν) (hl : l.Injective) {μ : n → ℤ}
    (hμ : IsKDominant ε (-l) μ) : ν (μ + l.lowerCount Eq) = μ ∧ s (μ + l.lowerCount Eq) = 1 := by sorry

lemma exists_isWeylFamily (hs : IsStraightening l s ν) (hl : l.Injective) :
    ∃ Y : (n → ℤ) → ℂ[n → ℤ], IsWeylFamily l (virtualChar ε s ν) Y := by sorry

lemma inner_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) (γ μ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν μ)⟫_ℂ = (alternant ε μ).coeff γ := by sorry

lemma orthonormal_virtualChar (hs : IsStraightening l s ν) (hl : l.Injective) :
    Orthonormal ℂ (toLp (E := ℂ) 2 (haarK ε) ℂ ∘
      fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦ virtualChar ε s ν (μ + l.lowerCount Eq)) := by sorry

lemma virtualChar_mem_span (hs : IsStraightening l s ν) (hl : l.Injective) (γ : n → ℤ) :
    virtualChar ε s ν γ ∈ Submodule.span ℂ (Set.range fun μ : {μ : n → ℤ // IsKDominant ε (-l) μ} ↦
      virtualChar ε s ν (μ + l.lowerCount Eq)) := by sorry

end New.Orbital.IsStraightening

lemma New.Orbital.integral_mul_dsCoeff_apply_conj {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) (y : maxCompactU ε) (x : n → Circle) :
    (∫ g : USign ε, d * ψ g) (y * diagTorusK x * y⁻¹) =
      torusEval x D * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :) := by sorry

lemma New.Orbital.inner_virtualChar_formalDegree_smul_integral (hl : l.Injective)
    {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ} {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) {d : C(maxCompactU ε, ℂ)} {D : ℂ[n → ℤ]}
    (hd : ∀ (y : maxCompactU ε) (x : n → Circle), d (y * diagTorusK x * y⁻¹) = torusEval x D)
    {ψ : C(USign ε, C(maxCompactU ε, ℂ))}
    (hψ : ∀ (g : USign ε) (k : maxCompactU ε), ψ g k = l.dsCoeff (g⁻¹ * k * g :))
    (h_int : Integrable fun g : USign ε ↦ d * ψ g) {m : (n → ℤ) → ℕ}
    (int_m : ∀ γ : n → ℤ, Integrable fun g : USign ε ↦ ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε)
    (hm : ∀ γ : n → ℤ, l.formalDegree * ∫ g : USign ε, ∫ k : maxCompactU ε,
      l.dsCoeff (g⁻¹ * k * g :) * starRingEnd ℂ ((toHCParam ε (ν γ)).kTypeChar k) ∂haarK ε = m γ)
    (γ : n → ℤ) :
    ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
      toLp (E := ℂ) 2 (haarK ε) ℂ (l.formalDegree • ∫ g : USign ε, d * ψ g)⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ)) := by sorry

lemma New.Orbital.exists_int_rootProd_pow (r : ℤˣ → ℤˣ → Prop) [DecidableRel r] (N : ℕ) :
    ∃ Z : ℤ[n → ℤ], mapRingHom (n → ℤ) (castRingHom ℂ) Z = l.rootProd r ^ N := by sorry

structure New.Orbital.IsOrbitalLaurent (D P : ℂ[n → ℤ]) : Prop where

  antisymm : IsWeylAntisymm ε P.coeff

  torusEval_eq (x : n → Circle) : torusEval x P = torusEval x (l.rootProd Eq * D) *
    (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))

  isConeSeriesMultiple : IsConeSeriesMultiple l (l.lowestKType + l.lowerCount Eq) D P

lemma New.Orbital.exists_classFun_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}
    (hs : IsStraightening l s ν) {Y : (n → ℤ) → ℂ[n → ℤ]}
    (hXY : IsWeylFamily l (virtualChar ε s ν) Y) :
    let D : ℂ[n → ℤ] := (-l).rootProd Ne ^ (4 * card n ^ 2 + 1)
    ∃ (h : C(maxCompactU ε, ℂ)) (m : (n → ℤ) → ℕ),
      (∀ (y : maxCompactU ε) (x : n → Circle), h (y * diagTorusK x * y⁻¹) = torusEval x D *
        (l.formalDegree * ∫ g : USign ε, l.dsCoeff (g⁻¹ * diagTorus ε x * g :))) ∧
      (∀ γ : n → ℤ, ⟪toLp (E := ℂ) 2 (haarK ε) ℂ (virtualChar ε s ν γ),
          toLp (E := ℂ) 2 (haarK ε) ℂ h⟫_ℂ =
        D.coeff.sum fun (β : n → ℤ) (c : ℂ) ↦ c * (s (-β + γ) * m (-β + γ))) ∧
      (∀ γ : n → ℤ, ν γ = l.lowestKType → m γ = 1) ∧
      ∀ γ : n → ℤ, m γ ≠ 0 → ν γ - l.lowestKType ∈ l.rootCone := by sorry

lemma New.Orbital.exists_laurent_orbital_integral [Nonempty n]
    (hg : l.HasLargeGap (10 * card n ^ 5)) :
    ∃ P : ℂ[n → ℤ], IsOrbitalLaurent l ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)) P := by sorry

end OrbitalLaurent
