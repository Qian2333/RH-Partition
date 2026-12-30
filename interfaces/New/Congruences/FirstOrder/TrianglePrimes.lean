import Lib.Cyclotomic.OddSha
import Lib.GaloisRep.TaylorWiles
import New.Congruences.FirstOrder.KummerMaps

open New Patching Function Finset Fintype Filter PadicInt WellFoundedLT OddPart

lemma New.Selmer.mul_prod_pow_sub_pow_dvd {ℓ : ℕ} [ThePrime ℓ] {t y h : ℕ} {u : ℤ_[ℓ]ˣ}
    (hy : t + 2 ≤ y) (hu : ∀ a ∈ Set.Ioo 0 t, (u ^ a).val - 1 ∣ ℓ ^ h) (a : Fin t) {n : ℤ_[ℓ]}
    (hn : n ∣ ℓ ^ (3 * h)) :
    n * ∏ k ∈ {a}ᶜ, ((u ^ a.val).val - (u ^ k.val).val) ∣ ℓ ^ (y * h) := by sorry

lemma New.Selmer.linearIndependent_of_notMem_span_Iio {F V J : Type} [Field F] [AddCommGroup V]
    [Module F V] [LinearOrder J] {v : J → V}
    (hv : ∀ j : J, v j ∉ Submodule.span F (v '' Set.Iio j)) : LinearIndependent F v := by sorry

lemma New.Selmer.surjective_of_linearIndependent_cast {ℓ ν : ℕ} [Fact ℓ.Prime] (hν : 0 < ν)
    {A ι : Type} [Group A] [Fintype ι] {ψ : ι → A → ZMod (ℓ ^ ν)}
    (h_mul : ∀ (i : ι) (a b : A), ψ i (a * b) = ψ i a + ψ i b)
    (h_indep : LinearIndependent (ZMod ℓ) fun (i : ι) (a : A) ↦ ((ψ i a).cast : ZMod ℓ)) :
    Surjective fun (a : A) (i : ι) ↦ ψ i a := by sorry

lemma New.Selmer.exists_isKummerMap_notMem_span {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} (hν : 0 < ν) (e : ℕ) (h_inf_places : 4 ≤ Core.numInfPlaces E)
    {I : Type} [Fintype I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (x i).place)
    (v : I → (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (ℓ ^ ν)).ker → ZMod ℓ) :
    ∃ (T : Finset (FinPlace (NumberField.maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)),
      familyPrimes ℓ x ⊆ T ∧ IsKummerMap e hx T ψ ∧
        reductionModL ψ ∉ Submodule.span (ZMod ℓ) (Set.range v) := by sorry

lemma New.Selmer.exists_apply_eq_prod_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} (γ : Gal(Ω/E)) {g : Gal(Ω/E)}
    (hg : cyclotomicCharMod Ω (ℓ ^ ν) g = 1) (s : Finset (Fin t)) :
    ∃ g' : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) g' = 1 ∧
      ∀ {d : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}, HasKummerType ν d ψ → ψ g' =
        (∏ a ∈ s, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ d -
          (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ a.val)) * ψ g := by sorry

lemma New.Selmer.exists_separating_element {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} (hν : 0 < ν) (γ : Gal(Ω/E)) (e : Fin t) {I : Type} [Fintype I]
    (ty : I → Fin t) {ψ : I → Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hψ : ∀ i : I, HasKummerType ν (ty i) (ψ i))
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))
    {ψ₀ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ₀ : HasKummerType ν e ψ₀)
    (h_notMem : reductionModL ψ₀ ∉
      Submodule.span (ZMod ℓ) (Set.range fun i : {i : I | ty i = e} ↦ reductionModL (ψ i))) :
    ∃ u : Gal(Ω/E), cyclotomicCharMod Ω (ℓ ^ ν) u = 1 ∧ (∀ i : I, ψ i u = 0) ∧
      ψ₀ u = ∏ k ∈ {e}ᶜ, ((cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ e.val -
        (cyclotomicCharMod Ω (ℓ ^ ν) γ).val ^ k.val) := by sorry

lemma New.Selmer.additive_apply_pow_mul_conj {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1)
    {f : Gal(Ω/E) → ZMod (ℓ ^ ν)}
    (hf : ∀ a b : Gal(Ω/E), cyclotomicChar Ω ℓ a = 1 →
      cyclotomicCharMod Ω (ℓ ^ ν) b = 1 → f (a * b) = f a + f b) :
    f (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))) =
      f g + f (conjGal g) + (f u - f (conjGal u)) := by sorry

lemma New.Selmer.HasKummerType.eventually_eq_two_mul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : HasKummerType ν e ψ)
    {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1) (hg : cyclotomicChar Ω ℓ g = 1)
    (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))), ψ s = 2 * ψ u := by sorry

lemma New.Selmer.evenClasses_eventually_eq_two_nsmul {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} (e : ℕ) {δ g u : Gal(Ω/E)} (hδ : cyclotomicChar Ω ℓ δ = 1)
    (hg : cyclotomicChar Ω ℓ g = 1) (hu : cyclotomicCharMod Ω (ℓ ^ ν) u = 1) :
    ∀ᶠ s in nhds (δ ^ ℓ ^ ν * (g * conjGal g * (u / conjGal u))),
      ∀ O : CoeffRing ℓ, ∀ c ∈ evenClasses O ∅ ν e, c s = 2 • c g := by sorry

lemma New.Selmer.exists_forall_of_wellFoundedLT {J X : Type} [Preorder J] [WellFoundedLT J]
    [Nonempty X] {P : ∀ j : J, (Set.Iio j → X) → X → Prop}
    (h_step : ∀ (f : J → X) (j : J),
      (∀ i : J, i < j → P i (fun k : Set.Iio i ↦ f k) (f i)) →
        ∃ x : X, P j (fun k : Set.Iio j ↦ f k) x) :
    ∃ f : J → X, ∀ j : J, P j (fun i : Set.Iio j ↦ f i) (f j) := by sorry

structure New.Selmer.TriangleEntry (ℓ : ℕ) (E : Type) [ThePrime ℓ] [Field E] [CMFieldWithRoot5040 E]
    (ν : ℕ) where

  frobeniusDatum : FrobeniusDatum E

  isNuSplitPlace : IsNuSplitPlace (ℓ := ℓ) ν frobeniusDatum

  avoidedPrimes : Finset (FinPlace (NumberField.maximalRealSubfield E))

  kummerCandidate : Gal(Ω/E) → ZMod (ℓ ^ ν)

structure New.Selmer.TriangleEntry.MayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t : ℕ} {K : Type} [Finite K] (ty : K → Fin t)
    (f : K → TriangleEntry ℓ E ν) (e : Fin t) (g : Gal(Ω/E)) (n : ℕ) (W : Set (FrobeniusDatum E))
    (q : TriangleEntry ℓ E ν) : Prop where

  isKummerMap : IsKummerMap e (fun i : {i : K | ty i = e} ↦ (f i).isNuSplitPlace) q.avoidedPrimes
    q.kummerCandidate

  familyPrimes_subset : familyPrimes ℓ (fun i : {i : K | ty i = e} ↦ (f i).frobeniusDatum) ⊆
    q.avoidedPrimes

  notMem_span : reductionModL q.kummerCandidate ∉
    Submodule.span (ZMod ℓ) (Set.range fun i : {i : K | ty i = e} ↦
      reductionModL (f i).kummerCandidate)

  two_mul_dvd : 2 * q.kummerCandidate q.frobeniusDatum.frob ∣ n

  apply_eq_zero (i : K) : (f i).kummerCandidate q.frobeniusDatum.frob = 0

  even_apply (O : CoeffRing ℓ) : ∀ z ∈ evenClasses O ∅ ν e, z q.frobeniusDatum.frob = 2 • z g

  primeBelowPlus_ne (i : K) : primeBelowPlus (f i).frobeniusDatum.place ≠ primeBelowPlus
    q.frobeniusDatum.place

  notMem_earlier (i : K) : primeBelowPlus q.frobeniusDatum.place ∉ (f i).avoidedPrimes

  notMem : primeBelowPlus q.frobeniusDatum.place ∉ q.avoidedPrimes

  mem : q.frobeniusDatum ∈ W

lemma New.Selmer.eventually_primeBelowPlus_notMem {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {T : Set (FinPlace (NumberField.maximalRealSubfield E))}
    (hT : T.Finite) :
    ∀ᶠ w : FinPlace E in cofinite, ↑ℓ ∉ w.asIdeal ∧ primeBelowPlus w ∉ T := by sorry

lemma New.Selmer.TriangleEntry.exists_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t y h : ℕ} {γ g : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (hty : t + 2 ≤ y)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h) (e : Fin t)
    (h_four : (4 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h)) (hg : cyclotomicChar Ω ℓ g = 1)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E),
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {I : Type} [Fintype I] (ty : I → Fin t) {f : I → TriangleEntry ℓ E ν}
    (primeBelow_inj : Injective fun i : I ↦ primeBelowPlus (f i).frobeniusDatum.place)
    (h_type : ∀ i : I, HasKummerType ν (ty i) (f i).kummerCandidate)
    (h_indep : LinearIndependent (ZMod ℓ) fun i : {i : I | ty i = e} ↦
      reductionModL (f i).kummerCandidate) :
    ∃ q : TriangleEntry ℓ E ν, MayFollow ty f e g (ℓ ^ (y * h)) W q := by sorry

instance New.Selmer.TriangleEntry.nonempty {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} : Nonempty (TriangleEntry ℓ E ν) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["ℓ", "E", "inst._@.New.Congruences.FirstOrder.TrianglePrimes.148012321._hygCtx._hyg.6", "inst._@.New.Congruences.FirstOrder.TrianglePrimes.148012321._hygCtx._hyg.9", "inst._@.New.Congruences.FirstOrder.TrianglePrimes.148012321._hygCtx._hyg.12", "ν"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma New.Selmer.TriangleEntry.exists_forall_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν t y h : ℕ} {γ : Gal(Ω/E)} (hν : 0 < ν)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (hty : t + 2 ≤ y)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h)
    {W : Set (FrobeniusDatum E)} (hW : ∀ g' : Gal(Ω/E),
      ∃ δ : Gal(Ω/E), cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g'))
    {J : Type} [Fintype J] [LinearOrder J] (ty : J → Fin t) {g : J → Gal(Ω/E)}
    (hg : ∀ j : J, cyclotomicChar Ω ℓ (g j) = 1) (h_four : Nonempty J → (4 : ℤ_[ℓ]) ∣ ℓ ^ (3 * h)) :
    ∃ f : J → TriangleEntry ℓ E ν, ∀ j : J, MayFollow (fun i : Set.Iio j ↦ ty i)
      (fun i : Set.Iio j ↦ f i) (ty j) (g j) (ℓ ^ (y * h)) W (f j) := by sorry

lemma New.Selmer.TriangleEntry.primeBelowPlus_injective_of_mayFollow {ℓ : ℕ} {E : Type} [ThePrime ℓ]
    [Field E] [CMFieldWithRoot5040 E] {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t}
    {g : J → Gal(Ω/E)} {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j)) :
    Injective fun j : J ↦ primeBelowPlus (f j).frobeniusDatum.place := by sorry

lemma New.Selmer.TriangleEntry.isTameGeneratorFamily {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {J : Type} (f : J → TriangleEntry ℓ E ν) :
    IsTameGeneratorFamily ν (fun j : J ↦ (f j).frobeniusDatum.place)
      (fun j : J ↦ (f j).frobeniusDatum.isPlaceOver.tameGenerator)
      fun j : J ↦ (f j).frobeniusDatum.frob := by sorry

lemma New.Selmer.TriangleEntry.nsmul_tameGenerator_eq_zero_of_mayFollow {ℓ : ℕ} {E : Type}
    [ThePrime ℓ] [Field E] [CMFieldWithRoot5040 E] {ν t n : ℕ} {W : Set (FrobeniusDatum E)}
    {J : Type} [Fintype J] [LinearOrder J] {ty : J → Fin t} {g : J → Gal(Ω/E)}
    {f : J → TriangleEntry ℓ E ν} (hf : ∀ j : J,
      MayFollow (fun i : Set.Iio j ↦ ty i) (fun i : Set.Iio j ↦ f i) (ty j) (g j) n W (f j))
    {O : CoeffRing ℓ} {j : J} {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (f i).frobeniusDatum.place) ν (ty j))
    (hz_tame : ∀ i : J, i < j → z (f i).frobeniusDatum.isPlaceOver.tameGenerator = 0)
    (hz_frob : ∀ i : J, i < j → ty i = ty j → z (f i).frobeniusDatum.frob = 0) :
    n • z (f j).frobeniusDatum.isPlaceOver.tameGenerator = 0 := by sorry

lemma New.Selmer.IsNuSplitPlace.prime_pow_dvd_q_sub_one {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] {ν : ℕ} {x : FrobeniusDatum E} (hx : IsNuSplitPlace (ℓ := ℓ) ν x) :
    ℓ ^ ν ∣ x.place.q - 1 := by sorry

lemma New.Selmer.isConjApart_of_injective_primeBelowPlus {E : Type} [Field E]
    [CMFieldWithRoot5040 E] {J : Type} {x : J → FrobeniusDatum E}
    (hx : Injective fun j : J ↦ primeBelowPlus (x j).place) :
    IsConjApart fun j : J ↦ (x j).place := by sorry

lemma New.Selmer.exists_isPrimeTriangle {ℓ : ℕ} {E : Type} [ThePrime ℓ] [Field E]
    [CMFieldWithRoot5040 E] (t : ℕ) {N y h : ℕ} {γ : Gal(Ω/E)} [NeZero N]
    (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (hN : N + t < y)
    (hγ_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ)
    (hγ_dvd : ∀ a ∈ Set.Ioo 0 t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h)
    (hy : ℓ ≤ y ^ 2 ∨ h = 0) (h_inf_places : 4 ≤ Core.numInfPlaces E) {W : Set (FrobeniusDatum E)}
    (hW : ∀ (ν : ℕ) (g : Gal(Ω/E)), ∃ δ : Gal(Ω/E),
      cyclotomicChar Ω ℓ δ = 1 ∧ W ∈ mostFrobeniiAt E (δ ^ ℓ ^ ν * g)) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (ty : J →o {e : Fin t // 0 < e.val}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces E J (ℓ ^ ν),
        IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
          (fun j : J ↦ (Q.frobData j).frob) γ⁻¹ t ty (y * h) (y ^ 22 * h) ∧
        ∀ j : J, Q.frobData j ∈ W := by sorry

