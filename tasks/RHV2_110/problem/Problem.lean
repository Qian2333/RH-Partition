import Lib.General.Groups.BesselGroups
import Lib.General.Groups.CharacterTheory

noncomputable section

namespace New

section HallDefs

open Module Quot

variable (k : Type*) [Field k]

def SimClass : Type _ :=
  Quot fun a b : Σ n : ℕ, End k (Fin n → k) ↦
    ∃ e : (Fin a.fst → k) ≃ₗ[k] Fin b.fst → k, e.conj a.2 = b.2

@[implicit_reducible]
def Hall : Type _ := SimClass k → ℂ
  deriving AddCommGroup, Module ℂ, TopologicalSpace, T2Space, IsTopologicalAddGroup

variable {k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] (g : End k V) (c : SimClass k)

def simClassOf : SimClass k := Quot.mk _ ⟨finrank k V, (finBasis k V).equivFun.conj g⟩

@[simp]
lemma simClassOf_out : simClassOf c.out.2 = c := by sorry

abbrev StableSubspace : Type _ := {W : Submodule k V // ∀ x ∈ W, g x ∈ W}

variable {g} (W : StableSubspace g) (n : ℕ) (F : Hall k)

def StableSubspace.endOnSub : End k W := g.restrict W.prop

def StableSubspace.endOnQuot : V ⧸ (W : Submodule k V) →ₗ[k] V ⧸ (W : Submodule k V) :=
  W.val.mapQ _ g W.prop

abbrev SimClass.dim : ℕ := c.out.1

lemma SimClass.dim_mk (a : Σ n : ℕ, End k (Fin n → k)) :
    SimClass.dim (k := k) (Quot.mk _ a) = a.1 := by sorry

def SimClass.charpoly : SimClass k → Polynomial k :=
  lift (·.2.charpoly) fun _ _ ⟨_, h⟩ ↦ by simp [← h]

instance : Mul (Hall k) where
  mul f h := (∑ᶠ W : StableSubspace ·.out.2, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot))

@[simp]
def Hall.constOne : Hall k := fun _ ↦ 1

@[simp]
def Hall.rankPart : Hall k := fun c ↦ if c.dim = n then F c else 0

instance : One (Hall k) := ⟨.rankPart 0 .constOne⟩

def Hall.evalGL {n : Type*} [Fintype n] [DecidableEq n] (g : GL n k) :
    ℂ := F (simClassOf g.val.toLin')

end HallDefs

section HallAlgebra

open Module StableSubspace Submodule Function Finset LinearMap LinearEquiv Polynomial BilinForm
  AEval' Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

lemma simClassOf_eq_iff :
    simClassOf g = simClassOf g' ↔ ∃ e : V ≃ₗ[k] V', ∀ x : V, e (g x) = g' (e x) := by sorry

lemma simClassOf_eq_of_equiv (e : V ≃ₗ[k] V') (he : ∀ x : V, e (g x) = g' (e x)) :
    simClassOf g = simClassOf g' := by sorry

lemma exists_equiv_simClassOf_out (g : End k V) :
    ∃ e : (Fin (simClassOf g).dim → k) ≃ₗ[k] V, ∀ x : Fin (simClassOf g).dim → k,
      e ((simClassOf g).out.2 x) = g (e x) := by sorry

@[simp]
lemma dim_simClassOf : (simClassOf g).dim = finrank k V := by sorry

@[simp]
lemma charpoly_simClassOf : (simClassOf g).charpoly = g.charpoly := by sorry

@[ext]
lemma Hall.ext (H : ∀ (n : ℕ) (g : End k (Fin n → k)), f (simClassOf g) = h (simClassOf g)) :
    f = h := by sorry

lemma Hall.mul_apply (c : SimClass k) :
    (f * h) c =
      ∑ᶠ W : StableSubspace c.out.2, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) := by sorry

lemma Hall.mul_apply_eq_zero_of_dim_lt {m n : ℕ} (hf : ∀ c : SimClass k, c.dim < m → f c = 0)
    (hh : ∀ c : SimClass k, c.dim < n → h c = 0) (c : SimClass k) (hc : c.dim < m + n) :
    (f * h) c = 0 := by sorry

@[simp]
lemma Hall.add_apply (c : SimClass k) : (f + h) c = f c + h c := by sorry

@[simp]
lemma Hall.zero_apply (c : SimClass k) : (0 : Hall k) c = 0 := by sorry

@[simp]
theorem Hall.neg_apply (c : SimClass k) : (-f) c = -f c := by sorry

@[simp]
lemma Hall.smul_apply (a : ℂ) (c : SimClass k) : (a • f) c = a * f c := by sorry

@[simp]
lemma Hall.one_apply (c : SimClass k) : (1 : Hall k) c = if c.dim = 0 then 1 else 0 := by sorry

abbrev blockTriangularEnd (a : End k V) (b : End k V') (x : V' →ₗ[k] V) : V' × V →ₗ[k] V' × V :=
  (b.prod x).coprod (LinearMap.prod 0 a)

instance fintypeStableSubspace [Finite k] : Fintype (StableSubspace g) :=
  have := @finite_of_finite k V
  .ofFinite _

instance fintypeLinearHom [Finite k] : Fintype (V →ₗ[k] V') := @.ofFinite _ (finite_of_finite k)

lemma simClassOf_endOnQuot (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (W : StableSubspace g) (h_surj : Surjective p) (h_ker : (W : Submodule k V) = p.ker) :
    simClassOf W.endOnQuot = simClassOf g' := by sorry

lemma simClassOf_endOnSub (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    {U : StableSubspace g'} (h_inj : Injective p) (h_range : p.range = (U : Submodule k V')) :
    simClassOf U.endOnSub = simClassOf g := by sorry

def StableSubspace.comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (U : StableSubspace g') : StableSubspace g :=
  ⟨Submodule.comap p U, fun x hx ↦ by simpa [hp] using U.prop (p x) hx⟩

@[simp]
lemma simClassOf_endOnSub_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_ker : p.ker = ⊥) (U : StableSubspace g') (h_le : (U : Submodule k V') ≤ p.range) :
    simClassOf (StableSubspace.comap p hp U).endOnSub = simClassOf U.endOnSub := by sorry

open scoped Classical in

lemma StableSubspace.sum_comap [Finite k] (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (F : StableSubspace g → ℂ) :
    ∑ W : StableSubspace g with p.ker ≤ W.val, F W =
      ∑ W : StableSubspace g' with W.val ≤ p.range, F (comap p hp W) := by sorry

@[simp]
lemma simClassOf_endOnQuot_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_range : p.range = ⊤) (U : StableSubspace g') :
    simClassOf (StableSubspace.comap p hp U).endOnQuot = simClassOf U.endOnQuot := by sorry

variable [Finite k]

@[local simp]
lemma Hall.mul_simClassOf :
    (f * h) (simClassOf g) =
      ∑ᶠ W : StableSubspace g, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) := by sorry

lemma exists_nondegenerate_mul_form (I : Ideal k[X]) [Module.Finite k (k[X] ⧸ I)] :
    ∃ L : Dual k (k[X] ⧸ I), BilinForm.Nondegenerate ((LinearMap.mul k (k[X] ⧸ I)).compr₂ L) := by sorry

lemma simClassOf_eq_dualMap : simClassOf g = simClassOf g.dualMap := by sorry

open scoped Classical in

instance : CommRing (Hall k) := by
  refine' { mul_assoc := _, .. } <;> intros <;> ext _ g

  any_goals solve
    | simp [simClassOf_endOnQuot (g' := g) 1 _ ⟨⊥, _⟩ surjective_id rfl,
        simClassOf_endOnSub (g := g) .id, finsum_eq_sum_of_fintype, injective_id, finrank_zero_iff,
        subsingleton_iff_eq_bot, Subtype.coe_eq_iff, mul_add, sum_add_distrib, add_mul]
  ·

    have h_sums_sub (W : StableSubspace g) :=
      sum_comap (g := W.endOnSub) W.val.subtype (congrFun rfl)
    have h_sums_quot (W : StableSubspace g) :=
      sum_comap (g' := W.endOnQuot) W.val.mkQ (by aesop)
    simp_all [mul_assoc, sum_comm, sum_filter, finsum_eq_sum_of_fintype, sum_mul, mul_sum]

    congr!
    apply simClassOf_endOnQuot ((mkQ _).submoduleComap _) ?h_comm _ ?h_surj
    case h_comm => tauto
    case h_surj =>
      rintro ⟨⟨x⟩⟩
      tauto
    simp [submoduleComap, ker_restrict]
    rfl
  ·

    nth_rw 2 [simClassOf_eq_dualMap]
    rw [Hall.mul_simClassOf, Hall.mul_simClassOf, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype]
    refine sum_nbij' (⟨dualAnnihilator ·, by aesop⟩)
      (⟨dualCoannihilator ·, by grind [mem_dualCoannihilator, g.dualMap_apply]⟩) ?_ ?_ ?_ ?_ ?_
    all_goals simp_intro W [Subspace.dualCoannihilator_dualAnnihilator_eq]
    rw [simClassOf_eq_dualMap, mul_comm, simClassOf_eq_dualMap,
      simClassOf_endOnSub W.val.mkQ.dualMap, simClassOf_endOnQuot W.val.subtype.dualMap]
    ·
      aesop
    · exact dualMap_surjective_of_injective (Submodule.injective_subtype _)
    ·
      aesop
    ·
      aesop
    · exact dualMap_injective_of_surjective (mkQ_surjective _)
    ·
      aesop (add simp [range_dualMap_mkQ_eq])

lemma Hall.one_sub_constOne_pow_apply_eq_zero (m : ℕ) :
    ∀ c : SimClass k, c.dim < m → ((1 - constOne : Hall k) ^ m) c = 0 := by sorry

instance : Algebra ℂ (Hall k) := by

  refine Algebra.ofModule ?_ ?_ <;>
    aesop (add simp [mul_sum, finsum_eq_sum_of_fintype]) (add 1% (by ring))

lemma Hall.isUnit_constOne : IsUnit (constOne : Hall k) := by sorry

end

end HallAlgebra

end New

namespace New.Hall

section CoproductDefs

open Module ComplexConjugate Ring

variable {k : Type*} [Field k] [Finite k] (n : ℕ) (F H : Hall k)

def blockAverage : SimClass k → Hall k :=
  fun a b ↦ finMean fun x ↦ F (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))

abbrev moebius : Hall k := constOne⁻¹ʳ

abbrev mulMoebius : Hall k := fun c ↦ F c * moebius c

def IsCuspidal : Prop := ∀ a b : SimClass k, a.dim ≠ 0 → b.dim ≠ 0 → F.blockAverage a b = 0

def rankInner : ℂ :=
  finMean fun g : (End k (Fin n → k))ˣ ↦ conj (F (simClassOf g.1)) * H (simClassOf g.1)

def skew : Hall k := fun a ↦ rankInner n F (H.blockAverage a)

variable (k) {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

@[simp]
def brauerLift : Hall k := fun c ↦ ((c.charpoly.aroots K).map η).sum

def greenCuspidal : Hall k := (brauerLift k η).mulMoebius * constOne

end CoproductDefs

section MackeyFormula

open Module Submodule.Quotient StableSubspace Free LinearMap Fintype QuotientAddGroup

variable {k V W : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]
  (F H : Hall k) (a : End k V) (b : End k W)

lemma blockAverage_simClassOf :
    F.blockAverage (simClassOf a) (simClassOf b) =
      finMean fun x : W →ₗ[k] V ↦ F (simClassOf (blockTriangularEnd a b x)) := by sorry

omit [Finite k] [Module.Finite k V] [Module.Finite k W] in

lemma exists_restrict_eq_and_mapQ_eq {A : Submodule k V} {B : Submodule k W} (α : B →ₗ[k] A)
    (β : W ⧸ B →ₗ[k] V ⧸ A) :
    ∃ (y : W →ₗ[k] V) (hy : ∀ w ∈ B, y w ∈ A), y.restrict hy = α ∧ B.mapQ A y hy = β := by sorry

private lemma sum_blockAverage_mul_blockAverage_eq :
    ∑ A : StableSubspace a,
        (F.blockAverage (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot))
          (simClassOf b) =
      ∑ P : StableSubspace a × StableSubspace b,
        (∑ z : (P.2.1 →ₗ[k] P.1.1) × (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1),
          F (simClassOf (blockTriangularEnd P.1.endOnSub P.2.endOnSub z.1)) *
            H (simClassOf (blockTriangularEnd P.1.endOnQuot P.2.endOnQuot z.2))) /
          ((Fintype.card (P.2.1 →ₗ[k] P.1.1) * Fintype.card (W ⧸ P.2.1 →ₗ[k] V ⧸ P.1.1) : ℕ) :
            ℂ) := by sorry

lemma blockAverage_mul :
    (F * H).blockAverage (simClassOf a) (simClassOf b) =
      ∑ A : StableSubspace a,
        (F.blockAverage (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot))
          (simClassOf b) := by sorry

lemma blockAverage_of_dim_eq_zero {o : SimClass k} (h_dim : o.dim = 0) (a : SimClass k) :
    F.blockAverage o a = F a ∧ F.blockAverage a o = F a := by sorry

omit [Finite k] in

lemma charpoly_endOnSub_mul_endOnQuot (U : StableSubspace a) :
    U.endOnSub.charpoly * U.endOnQuot.charpoly = a.charpoly := by sorry

end MackeyFormula

section InductionMean

open Module Pointwise LinearMap GeneralLinearGroup StableSubspace Submodule Finset MulAction

attribute [local instance low] Fintype.ofFinite

variable {k V ι : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {F H : Hall k} {a : End k V} (n : ℕ) (X A B : Hall k) [Fintype ι]

omit [Finite k] in

lemma simClassOf_out_eq_one_iff :
    (∀ x : Fin (Quot.out (simClassOf a)).fst → k, (simClassOf a).out.2 x = x) ↔ a = 1 := by sorry

lemma rankInner_eq_classInner_simClassOf :
    rankInner (finrank k V) F H =
      classInner (fun g : (End k V)ˣ ↦ F (simClassOf g.val)) fun g : (End k V)ˣ ↦
        H (simClassOf g.val) := by sorry

lemma classInner_evalGL [DecidableEq ι] :
    classInner (G := GL ι k) F.evalGL H.evalGL = rankInner (Fintype.card ι) F H := by sorry

lemma rankInner_mul_eq_sum_skew :
    rankInner n (A * B) X =
      ∑ p ∈ HasAntidiagonal.antidiagonal n, rankInner p.1 A (skew p.2 B X) := by sorry

end InductionMean

section SkewOperator

open Module Finset

variable {k : Type*} [Field k] [Finite k]
  {F H c f : Hall k} {d n : ℕ} {o : SimClass k} (hc : c.IsCuspidal) (hd : d ≠ 0)

lemma rankInner_mul_eq_rankInner_skew (hf : ∀ c : SimClass k, c.dim ≠ d → f c = 0) :
    rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by sorry

omit [Finite k] in

lemma eq_simClassOf_zero_of_dim_eq_zero (h_dim : o.dim = 0) :
    o = simClassOf (0 : End k (Fin 0 → k)) := by sorry

@[simp]
lemma mul_apply_of_dim_zero (h_dim : o.dim = 0) : (F * H) o = F o * H o := by sorry

include hc hd

lemma rankInner_mul_of_isCuspidal :
    rankInner d c (F * H) =
      rankInner d c F * rankInner 0 constOne H + rankInner 0 constOne F * rankInner d c H := by sorry

lemma skew_of_isCuspidal : skew d f c = rankInner d f c • 1 := by sorry

lemma skew_mul : skew d c (F * H) = skew d c F * H + F * skew d c H := by sorry

end SkewOperator

end New.Hall

namespace New

open Matrix Function Hall GeneralLinearGroup Finset Fintype Equiv

variable {k m n ι : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq n]
  [LinearOrder ι] (b : n → ι) (F : ι → Hall k)

lemma simClassOf_submatrix [DecidableEq m] (e : m ≃ n) (M : Matrix n n k) :
    simClassOf (M.submatrix e e).toLin' = simClassOf M.toLin' := by sorry

lemma exists_eq_evalGL {Y : GL n k → ℂ} (h_conj : IsClassFunction Y) :
    ∃ X : Hall k, Y = Hall.evalGL X := by sorry

lemma classInner_evalGL_prod [Finite k] {s : Finset ι} (hs : ∀ i : n, b i ∈ s) (Y : GL n k → ℂ)
    (hY : IsClassFunction Y) :
    classInner (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})).evalGL Y =
      classInner (∏ a ∈ s, (F a).evalGL ∘ blockHom b a) fun g : parabolic (R := k) b ↦ Y g.val := by sorry

end New

end
