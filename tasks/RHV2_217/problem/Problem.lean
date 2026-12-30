import Lib.General.LinearAlgebra.HermiteForm

noncomputable section

namespace New

open Matrix Module Submodule LinearMap Finsupp LinearEquiv IsDiscreteValuationRing Ideal

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

class PadicIntegerRing (O : Type*) (ℓ : outParam ℕ) [Fact ℓ.Prime]
    [CommRing O] extends Algebra ℤ_[ℓ] O, DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O,
  Ring.HasFiniteQuotients O

instance [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["O", "inst._@.Lib.General.Algebra.FittingIdealsAndLengths.3229287875._hygCtx._hyg.7", "a", "h", "inst._@.Lib.General.Algebra.FittingIdealsAndLengths.3229287875._hygCtx._hyg.122"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

@[simp]
def relEval : (Γ →₀ Matrix n n O) →ₗ[Matrix n n O] (Γ → n → B) →ₗ[O] n → B :=
  (bilinearCombination (Matrix n n O) O).flip

def obeying : Submodule O (Γ → n → B) := ⨅ f ∈ R, (relEval B f).ker

def mapRel (f : Γ →₀ Matrix n n O) : Γ →₀ Matrix n n O' := f.mapRange e.mapMatrix (by simp)

def relationsOn : Set (Γ →₀ Matrix n n O) := {f : Γ →₀ Matrix n n O | ∀ z ∈ Z, relEval O f z = 0}

def relLength : ℕ∞ := length A (S ⧸ T.submoduleOf S)

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by sorry

lemma relLength_eq_length_map_mkQ : relLength S T = length A (S.map T.mkQ) := by sorry

lemma relLength_comap : relLength S (Submodule.comap f T') = relLength (S.map f) T' := by sorry

lemma relLength_iInf_le (T : m → Submodule A M) :
    relLength S (⨅ i : m, T i) ≤ ∑ i : m, relLength S (T i) := by sorry

lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by sorry

@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by sorry

variable {R B S T Z}

lemma smul_quot_eq_zero_of_dvd (h_dvd : a ∣ p) (b : QuotSpan a) : p • b = 0 := by sorry

lemma Selmer.nsmul_quot_eq_zero {ℓ M : ℕ} (h_dvd : a ∣ (ℓ : O) ^ M) :
    ∀ x : QuotSpan a, ℓ ^ M • x = 0 := by sorry

lemma relEval_apply (f : Γ →₀ Matrix n n O) (c : Γ → n → B) :
    relEval B f c = f.sum fun (γ : Γ) (x : Matrix n n O) ↦ x • c γ := by sorry

lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0 := by sorry

lemma comp_mem_obeying_iff :
    (fun (g : Γ) (i : n) ↦ φ (c g i)) ∈ obeying R B' ↔
      ∀ f ∈ R, ∀ i : n, φ (relEval B f c i) = 0 := by sorry

lemma mkQ_mem_obeying_relationsOn (z : Γ → n → O) (hz : z ∈ Z) :
    (fun (g : Γ) (i : n) ↦ (Ideal.span {a}).mkQ (z g i)) ∈
      obeying (relationsOn Z) (QuotSpan a) := by sorry

def cocycleRelations [Mul Γ] (ρ : Γ → Matrix n n O) : Set (Γ →₀ Matrix n n O) :=
  {f : Γ →₀ Matrix n n O | ∃ g h : Γ, f = .single (g * h) 1 - .single g 1 - .single h (ρ g)}

lemma mem_obeying_cocycleRelations [Mul Γ] {ρ : Γ → Matrix n n O} :
    c ∈ obeying (cocycleRelations ρ) B ↔ ∀ g h : Γ, c (g * h) = c g + ρ g • c h := by sorry

lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by sorry

lemma relLength_mono {S' T' : Submodule A M} (hS : S ≤ S') (hT : T' ≤ T) :
    relLength S T ≤ relLength S' T' := by sorry

@[simp]
lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by sorry

lemma length_mono (h_le : S ≤ T) : length A S ≤ length A T := by sorry

lemma length_le_of_le_map (S : Submodule A M) (h_le : T' ≤ Submodule.map f S) :
    length A T' ≤ length A S := by sorry

variable [DVR O]

lemma length_obeying_relationsOn_le [Nonempty n] [Module.Finite O Z] :
    length O (obeying (relationsOn Z) B) ≤ finrank O Z * length O B := by sorry

@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := by sorry

lemma addVal_prod (f : m → O) : addVal O (∏ i : m, f i) = ∑ i : m, addVal O (f i) := by sorry

lemma length_ker_le_addVal_det (M : Matrix n n O) (p : O) :
    length O (ker (M • 1 : End O (n → QuotSpan p))) ≤ addVal O M.det := by sorry

lemma OddPart.length_le_of_detecting_points {n : m → ℕ} {q : m → Γ} {Z : Submodule O (Γ → B)}
    (e : B ≃ₗ[O] QuotSpan p) (h_kill : ∀ z ∈ Z, ∀ i : m, n i • z (q i) = 0)
    (h_detect : ∀ z ∈ Z, (∀ i : m, z (q i) = 0) → z = 0) :
    length O Z ≤ addVal O (∏ i : m, n i : ℕ) := by sorry

lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),

      (∀ i : n, M i ∈ L) ∧

      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧

      addVal O (det M) ≤ length O S := by sorry

end New

section RelativeLength

open Module Submodule Cardinal

namespace New.Lift

variable {p : ℕ}
  {V : Type*} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]
  {L L' L'' : Submodule ℤ_[p] V} {m n : ℕ}

lemma relLength_trans (h_left : relLength L L' ≤ m) (h_right : relLength L' L'' ≤ n) :
    relLength L L'' ≤ ↑(m + n) := by sorry

lemma relLength_le_of_prime_smul_mem {T : Submodule ℤ_[p] V}
    (h_kill : ∀ x ∈ T, (p : ℤ_[p]) • x ∈ L')
    (h_rel : ∀ x : Fin (m + 1) → T, ∃ (a : Fin (m + 1) → ℤ_[p]) (j : Fin (m + 1)),
      a j = 1 ∧ ∑ i : Fin (m + 1), a i • (x i : V) ∈ L') :
    relLength T L' ≤ m := by sorry

lemma relLength_le_of_relations (t : ℕ) (h_kill : ∀ x ∈ L, p ^ t • x ∈ L')
    (h_rel : ∀ x : Fin (m + 1) → V,
      (∀ j : Fin (m + 1), x j ∈ L ∧ (p : ℤ_[p]) • x j ∈ L') →
      ∃ (a : Fin (m + 1) → ℤ_[p]) (j : Fin (m + 1)), a j = 1 ∧ ∑ i : Fin (m + 1), a i • x i ∈ L') :
    relLength L L' ≤ ↑(t * m) := by sorry

end New.Lift

end RelativeLength

namespace New.Selmer

section FittingIdeal

open Matrix Submodule Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (N : Submodule R (ι → R))

def fittingIdeal : Ideal R := Ideal.span (det '' {B : Matrix ι ι R | ∀ i : ι, B i ∈ N})

variable {N}

lemma fittingIdeal.sup_smul_top_le {I : Ideal R} :
    fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I := by sorry

lemma mul_det_mem_fittingIdeal {r : R} {v : ι → R} (h_smul : r • v ∈ N) {s : Matrix ι ι R}
    (hs : ∀ i : ι, s i ∈ N ∨ s i = v) :
    r * det s ∈ fittingIdeal N := by sorry

lemma fittingIdeal.mul_mem_of_smul_mem {r : R} {v : ι → R} (h_smul : r • v ∈ N) :
    ∀ d ∈ fittingIdeal (N ⊔ R ∙ v), r * d ∈ fittingIdeal N := by sorry

lemma fittingIdeal.exists_ge_mul_prod_mem {J : Type*} [LinearOrder J] {I : Finset J} {v : J → ι → R}
    (r : J → R)
    (h_step : ∀ j ∈ I, ∀ K : Submodule R (ι → R), N ≤ K → ↑I ∩ Set.Iio j ⊆ v ⁻¹' K →
      r j • v j ∈ K) :
    ∃ K : Submodule R (ι → R), N ≤ K ∧ ↑I ⊆ v ⁻¹' K ∧
      ∀ d ∈ fittingIdeal K, d * ∏ j ∈ I, r j ∈ fittingIdeal N := by sorry

end FittingIdeal

section FittingDuality

open Submodule Module IsDiscreteValuationRing

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) (p : O)

noncomputable def formsMod : Submodule O (G → Unit → QuotSpan p) :=
  (((N.restrictScalars O).comap Φ).compatibleMaps ⊥).map
    (LinearMap.pi fun g ↦ LinearMap.applyₗ (z g))

omit [DVR O] in
variable {Φ z N p} in

lemma mem_formsMod {f : G → Unit → QuotSpan p} :
    f ∈ formsMod Φ z N p ↔
      ∃ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
        (∀ ⦃v : n → O⦄, Φ v ∈ N → Ψ v = 0) ∧ Ψ ∘ z = f := by sorry

omit [DVR O] in
variable {Φ p} in

lemma formsMod_anti {N N' : Submodule R (ι → R)} (h_le : N ≤ N') :
    formsMod Φ z N' p ≤ formsMod Φ z N p := by sorry

variable {Φ N p}

lemma mem_of_forall_form_eq_zero [Fintype n] (hp : p ≠ 0) (hN : ∀ v : n → O, Φ (p • v) ∈ N)
    {v : n → O}
    (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃u : n → O⦄, Φ u ∈ N → Ψ u = 0) → Ψ v = 0) :
    Φ v ∈ N := by sorry

omit [DVR O] in

lemma exists_pow_smul_notMem_and_succ_mem {ϖ : O} {m : ℕ} {v : n → O}
    (hp_pow : Associated p (ϖ ^ m)) (hN : ∀ v : n → O, Φ (p • v) ∈ N) (hvN : Φ v ∉ N) :
    ∃ k : ℕ, Φ (ϖ ^ k • v) ∉ N ∧ Φ (ϖ ^ (k + 1) • v) ∈ N := by sorry

lemma map_mkQ_formsMod_lt {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
    {Φ : (n → O) →ₗ[O] ι → R} (z : G → n → O) {N : Submodule R (ι → R)} {p : O} [Fintype n]
    (hp : p ≠ 0) (hN : ∀ u : n → O, Φ (p • u) ∈ N)
    {N' : Submodule R (ι → R)} (h_le : N ≤ N') {V : Submodule O (G → Unit → QuotSpan p)}
    {v : n → O} (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) {a : O}
    (h_notMem : Φ (a • v) ∉ N) (h_mem : Φ (a • v) ∈ N') :
    (formsMod Φ z N' p).map V.mkQ < (formsMod Φ z N p).map V.mkQ := by sorry

lemma fittingIdeal.exists_addVal_le_relLength [Fintype n] (hp : p ≠ 0)
    (hN : ∀ v : n → O, Φ (p • v) ∈ N) [IsNoetherianRing R] [Fintype ι] [DecidableEq ι]
    (V : Submodule O (G → Unit → QuotSpan p)) :
    ∃ (c : O) (K : Submodule R (ι → R)), N ≤ K ∧

      addVal O c ≤ relLength (formsMod Φ z N p) V ∧

      (∀ ⦃v : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) → Φ v ∈ K) ∧

      ∀ d ∈ fittingIdeal K, c • d ∈ fittingIdeal N := by sorry

end FittingDuality

end New.Selmer

end
