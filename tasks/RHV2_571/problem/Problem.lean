import Lib.Weil.DualPair.KernelLaws
import Lib.Weil.Lift

noncomputable section

namespace New.Exchange

open NumberField CompactlySupported Space Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

def kernelPair (d : Bool) : GInf E s → ℂ := typeKernel (negIf d l) s

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

abbrev modLift (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

abbrev modTransposedLift (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

theorem pairWeil_modDatum_single {a b : AutChar E} {x y : Matrix n' n 𝔪.ResidueRing}
    {v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))}
      (k : stdLevel E n)
    (k' : stdLevel E n') (hx : x = (𝔪.reductionGL k')⁻¹.val * y * (𝔪.reductionGL k).val := by
      simp
      rfl) :
    let g := ((1, k.val), 1, k'.val)
    pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
      pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by sorry

def IsConjKernelPair : Prop := ∀ d : Bool, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)

def IsEdgeFamily (d : Bool) (Φ : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  IsConjKernelPair k ∧ IsConjKernelPair k' ∧
  ∃ (γ γ' : InfinitePlace E → ℤ) (ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ),
    (∀ i : I, (a i n).HasWeight γ (ψ i)) ∧ (∀ i : I, (a i n').HasWeight γ' (ψ i)) ∧
    New.IsEdge (realPairWeil γ γ') (k d) (k' d) (polyVector (realSigns E (homSigns s s')) Φ)

omit [WeilData E] in

theorem isConjKernelPair_kernelPair {d : Bool} [Nonempty n]
    (h_gap_d : ∀ w : InfinitePlace E, (toHCParam s (negIf d l w)).HasLargeGap 0) :
    IsConjKernelPair (kernelPair l s) := by sorry

theorem isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    {ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ} (d : Bool)
    (hγ : ∀ i : I, (a i n).HasWeight γ (ψ i)) (hγ' : ∀ i : I, (a i n').HasWeight γ' (ψ i))
    (h_corr : ParamsCorrespond γ γ' (negIf d l) (negIf d l') s s') :
    IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic γ γ' (negIf d l) (negIf d l') s s') := by sorry

section Pair

abbrev pairLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T a b) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

abbrev pairTransposedLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T a b).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

def IsPairEdge (a b : I → AutChar E) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  ∃ γ γ' : InfinitePlace E → ℤ,
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ) ∧
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ) ∧
    IsEdge (realPairWeil γ γ') e e' (polyVector (realSigns E (homSigns s s')) P)

variable {a b : I → AutChar E} {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}

lemma isPairEdge_of_isJointHarmonic [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    (ha : ∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ)
    (hb : ∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ)
    {Φ : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (.std s' s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) :
    IsPairEdge a b (typeKernel l s) (typeKernel l' s')
      (∏ w : InfinitePlace E, MvPolynomial.rename (fun p : n' × n ↦ (w, p)) (Φ w)) := by sorry

lemma IsEdgeFamily.isPairEdge {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (k d) (k' d) P := by sorry

lemma IsEdgeFamily.isPairEdge_star {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (star (k !d)) (star (k' !d)) P := by sorry

lemma IsPairEdge.isCuspKernel (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 e := by sorry

lemma IsPairEdge.isCuspKernel_star (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 (star e') := by sorry

lemma IsPairEdge.isArrow (hP : IsPairEdge a b e e' P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

lemma IsPairEdge.isArrow_lift (hP : IsPairEdge a b e e' P) (S : Space E n s) (T : Space E n' s')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

lemma IsPairEdge.isArrow_swap_star (hP : IsPairEdge a b e e' P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

lemma IsPairEdge.isArrow_swap (hP : IsPairEdge a b (star e) (star e') P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap e' e
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

lemma IsPairEdge.exists_lift_eq_realConv (hP : IsPairEdge a b e e' P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form e),
      lift (pairThetaKer S T (a i) (b i))
          (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) Q)) y =
        realConv α (pairLift S T (a i) (b i) P Ψ e e' y) := by sorry

variable (T) in
omit [WeilData E] in

lemma exists_integral_realConv_mul_realConv (he' : IsCuspKernel 0 (star e'))
    (α β : C_c(GInf E s', ℂ)) :
    ∃ r : ℂ, ∀ (y : T.Form e') (y' : T.Form (star e')),
      ∫ g : G E s', realConv α y g * realConv β y' g ∂T.quotMeasure =
        r * ∫ g : G E s', y g * y' g ∂T.quotMeasure := by sorry

end Pair

variable {a k k'} {d : Bool}

omit [WeilData E] in

lemma IsConjKernelPair.form_mem_rapidFunctions (hk : IsConjKernelPair k) (y : S.Form (k d)) :
    y.val ∈ S.rapidFunctions := by sorry

theorem IsEdgeFamily.isArrow_lift (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

theorem IsEdgeFamily.isArrow_swap (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

theorem IsEdgeFamily.isArrow_modDatum (hP : IsEdgeFamily a k k' d P) {i : I} :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by sorry

theorem IsEdgeFamily.exists_lift_eq_realConv (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k d)),
      lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) y.val =
        realConv α (modLift S T (a i) P x (k d) (k' d) y) := by sorry

theorem IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ κ : ℂ, ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k !d)) (z : T.Form (k' !d)),
      T.petersson z.val (star (lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) (star y.val))) =
        κ * inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y := by sorry

end New.Exchange

namespace New

open MeasureTheory Matrix Submodule Set Fintype Space Fock Exchange

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n'] [DecidableEq n'] [Fintype m'] [DecidableEq m']
  {s : n → ℤˣ} {t : m → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : Space E n s} {T : Space E m t}
  {S' : Space E n' s'} {T' : Space E m' t'}

lemma Space.height_reindex (e : n ≃ m) (he : s ∘ e.symm = t) (g : G E s) :
    (S.reindex e he).height (G.reindex (t := t) e he g) = S.height g := by sorry

lemma Space.integrable_moderate_mul_forms {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    {r : G E t} (hk : IsConjKernelPair k) (w : S.ModerateWeight T) (f : S.Form (k d))
    (y : T.Form e) :
    Integrable (fun z : G E s ↦ w.weightFn z * f z * y (w.comparisonMap z * r)) S.quotMeasure := by sorry

variable [WeilData E]

noncomputable def Space.periodPairing {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    (h : IsConjKernelPair k) (w : S.ModerateWeight T) (r : GInf E t) :
    S.Form (k d) →ₗ[ℂ] T.Form e →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun f y ↦ ∫ z : G E s, w.weightFn z * f z * y (w.comparisonMap z * (r, 1)) ∂S.quotMeasure)

    (fun f f' y ↦ by
      simp [show (f + f').val = f.val + f'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add, add_mul])
    (fun c f y ↦ by
      simp [show (c • f).val = c • f.val from rfl, ← integral_const_mul, mul_assoc, mul_left_comm])
    (fun f y y' ↦ by
      simp [show (y + y').val = y.val + y'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add])
    (fun c f y ↦ by
      simp [show (c • y).val = c • y.val from rfl, ← integral_const_mul, mul_left_comm])

lemma Exchange.IsEdgeFamily.isConjKernelPair_source {I : Type*}
    {a : I → ∀ (n : Type) [Fintype n], AutChar E} {k : Bool → GInf E s → ℂ}
    {k' : Bool → GInf E t → ℂ} {d : Bool}
    {P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ} (h : IsEdgeFamily a k k' d P) :
    IsConjKernelPair k := by sorry

lemma Exchange.IsEdgeFamily.isConjKernelPair_target {I : Type*}
    {a : I → ∀ (n : Type) [Fintype n], AutChar E} {k : Bool → GInf E s → ℂ}
    {k' : Bool → GInf E t → ℂ} {d : Bool}
    {P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ} (h : IsEdgeFamily a k k' d P) :
    IsConjKernelPair k' := by sorry

section

variable {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d d' : Bool}

lemma Exchange.integrable_kernel_mul_forms (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k')
    (a b : AutChar E) (N : S.ModerateWeight T') (y : S.Form (k d)) (f : S'.Form (k' d'))
    (φ : 𝒮 (T'.hom S')) :
    Integrable (fun p : G E s × G E s' ↦ N.weightFn p.1 * y p.1 *
        ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap p.1, p.2) φ) * f p.2))
      (S.quotMeasure.prod S'.quotMeasure) := by sorry

lemma Exchange.exists_continuousLinearMap_eq_integral_kernel_mul_forms
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') (a b : AutChar E) {𝔪 : Modulus E}
    (Ψ : Matrix n' m' 𝔪.ResidueRing → ℂ) (N : S.ModerateWeight T') (y : S.Form (k d))
    (f : S'.Form (k' d')) :
    ∃ L : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] ℂ,
      ∀ v : fockSpace (realSigns E (homSigns t' s')),
        L v = ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
            ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap g, x) (modDatum T' S' 𝔪 Ψ v)) * f x)
          ∂S'.quotMeasure ∂S.quotMeasure := by sorry

variable {e : GInf E t → ℂ}

omit [WeilData E] in

lemma Exchange.integrable_mul_weight_mul_forms (hk' : IsConjKernelPair k')
    (α : CompactlySupportedContinuousMap (GInf E t) ℂ) (M : S'.ModerateWeight T)
    (f : S'.Form (k' d')) (U : T.Form e) :
    Integrable (fun p : GInf E t × G E s' ↦
        α p.1 * (M.weightFn p.2 * f p.2 * U (M.comparisonMap p.2 * (p.1, 1))))
      (volume.prod S'.quotMeasure) := by sorry

lemma Exchange.integral_kernel_mul_forms_eq_integral_periodPairing
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') {a b a' b' : AutChar E} {𝔪 : Modulus E}
    {Ψ : Matrix m n 𝔪.ResidueRing → ℂ} {Ψ' : Matrix n' m' 𝔪.ResidueRing → ℂ}
    {N : S.ModerateWeight T'} {M : S'.ModerateWeight T}
    {Q : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ}
    {y : S.Form (k d)} (f : S'.Form (k' d')) {U : T.Form e}
    {α : CompactlySupportedContinuousMap (GInf E t) ℂ}
    (h_lift : lift (pairThetaKer S T a b)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s t)) Q)) y = realConv α U)
    (h_kernel : ∀ (g : G E s) (x : G E s'),
      N.weightFn g * modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x =
        M.weightFn x * modKernel S T a b 𝔪 Ψ Q g (M.comparisonMap x)) :
    ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
        (modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x * f x)
          ∂S'.quotMeasure ∂S.quotMeasure =
      ∫ r : GInf E t, α r * periodPairing hk' M r f U := by sorry

end

def Exchange.IsSeesawMatched {J : Type*} {X : J → Type} {𝔪 : J → Modulus E}
    {e₁ : GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d' : Bool} (hk' : IsConjKernelPair k')
    (T : Space E m t) (e₂ : GInf E t → ℂ) (a a' : J → ∀ (n : Type) [Fintype n], AutChar E)
    (Φ : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
    (W : ∀ o : J, Finset (X o)) (u : ∀ o : J, X o → ℂ) (c : J → ℂ)
    (y : ∀ o : J, X o → S.Form e₁) (f : ∀ o : J, X o → S'.Form (k' d'))
    (N : ∀ o : J, X o → S.ModerateWeight T')
      (Ψ' : ∀ o : J, X o → Matrix n' m' (𝔪 o).ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ) : Prop :=
  ∃ (Q : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
    (Ψ : ∀ o : J, X o → Matrix m n (𝔪 o).ResidueRing → ℂ) (M : ∀ o : J, X o → S'.ModerateWeight T),

    (∀ r : GInf E t, ∃ β : ℂ, ∀ o : J,
      ∑ i ∈ W o, u o i *
          periodPairing hk' (M o i) r (f o i) (modLift S T (a o) Φ (Ψ o i) e₁ e₂ (y o i)) =
        β * c o) ∧

    ∀ (o : J) (i : X o) (g : G E s) (x : G E s'),
      (N o i).weightFn g *
          modKernel T' S' (a' o m') (a' o n') (𝔪 o) (Ψ' o i) p ((N o i).comparisonMap g) x =
        (M o i).weightFn x *
          modKernel S T (a o n) (a o m) (𝔪 o) (Ψ o i) Q g ((M o i).comparisonMap x)

lemma Exchange.seesaw_periods (J : Type*) {X : J → Type}
    {a a' : J → ∀ (n : Type) [Fintype n], AutChar E} {𝔪 : J → Modulus E} {W : ∀ o : J, Finset (X o)}
    {c : J → ℂ} {k : Bool → GInf E s → ℂ} {l : Bool → GInf E t → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l' : Bool → GInf E t' → ℂ} {d d' : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ} {r : GInf E t'}
    {u : ∀ o : J, X o → ℂ} {y : ∀ o : J, X o → S.Form (k d)} {f : ∀ o : J, X o → S'.Form (k' !d')}
    {N : ∀ o : J, X o → S.ModerateWeight T'}
      {Ψ' : ∀ o : J, X o → Matrix n' m' (𝔪 o).ResidueRing → ℂ}
    (h_edge : IsEdgeFamily a k l d Φ) (h_edge' : IsEdgeFamily a' l' k' d' Φ')
    (h_span : ⊤ ≤ span ℂ {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ |
      IsSeesawMatched h_edge'.isConjKernelPair_target T (l d) a a' Φ W u c y f N Ψ' p}) :
    ∃ β : ℂ, ∀ o : J,
      ∑ i ∈ W o, u o i *
          periodPairing h_edge.isConjKernelPair_source (N o i) r (y o i)
            (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)) =
        β * c o := by sorry

end New

end
