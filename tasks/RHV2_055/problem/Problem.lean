import Lib.Adelic.Hecke.Basic
import Lib.General.Groups.BesselGroups

noncomputable section

section GeneralizedInverse

open Matrix

variable {k l m n : Type*} [Field k] [Fintype n] {x : Matrix m n k}

lemma New.exists_generalized_inverse {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M]
    [Module k N] (f : M →ₗ[k] N) :
    ∃ s : N →ₗ[k] M, ∀ x : M, f (s (f x)) = f x := by sorry

lemma New.Filling.exists_mul_eq_of_col_mem_range {y : Matrix m l k}
    (h_col : ∀ b : l, y.col b ∈ x.mulVecLin.range) : ∃ s : Matrix n l k, x * s = y := by sorry

lemma New.exists_mul_add_mul_eq_one [Fintype l] [Fintype m] [DecidableEq n] {y : Matrix n l k}
    (h_range : x.mulVecLin.ker ≤ y.mulVecLin.range) :
    ∃ (e : Matrix l n k) (b : Matrix n m k), y * e + b * x = 1 := by sorry

end GeneralizedInverse

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {n : Type*} [Fintype n] [DecidableEq n] {e : A}

abbrev IsValuationPair : Prop :=
  ∀ a b : A, ∃ e : R, e.val * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

lemma isValuationPair_valuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    IsValuationPair O.toSubring := by sorry

lemma IsValuationPair.top : IsValuationPair R → IsValuationPair (⊤ : Subring R) := by sorry

def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map
    { toFun g := e • g + (1 - e) • 1
      map_one' := by simp
      map_mul' := by simp [he.eq, mul_add, add_mul, smul_smul, mul_sub, sub_mul] }

lemma val_mul_cutGL_inv_mul (he : IsIdempotentElem e) (c d : GL n A) :
    (c * cutGL he (c⁻¹ * d)).val = e • d.val + (1 - e) • c.val := by sorry

def U.cutAt (he : IsIdempotentElem e) [StarRing A] (hs : star e = e) :
    U (1 : Matrix n n A) →* U (1 : Matrix n n A) :=
  ((cutGL he).comp (U 1).subtype).codRestrict (U 1) <| by
    simp_all [mem_U, cutGL, he.eq, mul_add, add_mul, smul_smul, mul_sub]

end New

section Smith

open Matrix Submodule Fintype GeneralLinearGroup

lemma New.IsValuationPair.directed_span_pivot {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    Directed (· ≤ ·) fun c : GL n R × GL n R ↦
      R ∙ ((map R.subtype c.fst).val * y * (map R.subtype c.snd).val) p p := by sorry

lemma New.IsValuationPair.exists_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    ∃ a b : GL n R, ∀ i j : n, ∃ w : R,
      w * ((map R.subtype a).val * y * (map R.subtype b).val) p p =
        ((map R.subtype a).val * y * (map R.subtype b).val) i j := by sorry

lemma New.exists_eq_mul_diagonal_mul_of_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] {M : Matrix n n A} {p : n} {w : n → n → R}
    (hw : ∀ i j : n, w i j * M p p = M i j) {k l : GL {i : n // i ≠ p} R} {d : {i : n // i ≠ p} → A}
    (h_block : (M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p) =
      (map R.subtype k).val * diagonal d * (map R.subtype l).val) :
    ∃ (lower upper : GL n R) (D : n → A),
      M = (map R.subtype lower).val * diagonal D * (map R.subtype upper).val := by sorry

lemma New.IsValuationPair.smith_normal_form {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) :
    ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d : n → A), y = k.val * diagonal d * k'.val := by sorry

end Smith

namespace New

open QuotientGroup Matrix Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

noncomputable def invTransposeGL : GL n R ≃* GL n R :=
  ⟨Equiv.mk (fun g ↦ transposeGL g⁻¹) (fun g ↦ transposeGL g⁻¹), by simp [← val_inj]⟩

lemma transposeGL_mem_intGL_iff (k : GL n R) : transposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by sorry

lemma invTransposeGL_apply (g : GL n R) : invTransposeGL g = transposeGL g⁻¹ := by sorry

@[simp]
lemma invTransposeGL_mem_intGL (k : GL n R) : invTransposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by sorry

lemma exists_invTransposeGL_inv_eq (hO : IsValuationPair O) (g : GL n R) :
    ∃ k ∈ intGL n O, invTransposeGL g⁻¹ = invTransposeGL k * g * k := by sorry

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

lemma IsHeckeFunction.heckeFun_adjoint (hf : IsHeckeFunction (intGL n O.toSubring) f) {σ : A →+* A}
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'}
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring))
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y)
    (hv' : v' ∈ levelSpace π' (intGL n O.toSubring)) :
    letI K : Subgroup (GL n F) := intGL n O.toSubring
    IsHeckeFunction K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      B (heckeFun π K f v) v' = B v (heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v') := by sorry

lemma IsHeckeFunction.apply_invTransposeGL_inv (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (g : GL n F) : f (invTransposeGL g⁻¹) = f g := by sorry

lemma IsHeckeFunction.heckeFun_heckeFun_eq_finsum {K : Subgroup (GL n F)} (hf : IsHeckeFunction K f)
    (hf' : IsHeckeFunction K f') (hv : v ∈ levelSpace π K) :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : GL n F ↦ ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x)) v := by sorry

lemma IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by sorry

end New

section AdelicRingDefs

open Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

def intVectors (n : Type*) : Submodule R (n → A) where
  carrier := {v : n → A | ∀ i : n, v i ∈ R}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_mem, R.smul_def]

def IsIntMatrix : Prop := ∀ (i : m) (j : n), M i j ∈ R

variable {R M N}

abbrev submoduleIndex (M M' : Submodule R (m → A)) : ℕ := M.toAddSubgroup.relIndex M'.toAddSubgroup

lemma IsIntMatrix.add (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M + N) := by sorry

lemma IsIntMatrix.sub (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M - N) := by sorry

lemma IsIntMatrix.smul {a : A} (ha : a ∈ R) (hM : IsIntMatrix R M) : IsIntMatrix R (a • M) := by sorry

lemma IsIntMatrix.transpose (hM : IsIntMatrix R M) : IsIntMatrix R Mᵀ := by sorry

lemma IsIntMatrix.one [DecidableEq n] : IsIntMatrix R (1 : Matrix n n A) := by sorry

lemma Filling.mem_span_unit_iff {g : Aˣ} {x : A} : x ∈ R ∙ g.val ↔ g⁻¹.val * x ∈ R := by sorry

variable [Fintype n]

lemma IsIntMatrix.mulVec {v : n → A} (hM : IsIntMatrix R M) (hv : v ∈ intVectors R n) :
    M *ᵥ v ∈ intVectors R m := by sorry

lemma IsIntMatrix.mul {N : Matrix n l A} (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) :
    IsIntMatrix R (M * N) := by sorry

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

class IsStarStable : Prop where

  star_mem {a : A} : a ∈ R → star a ∈ R

class IsAdelic (R : outParam (Subring A)) : Prop extends IsStarStable R where

  isOpen_isCompact : IsOpen (R : Set A) ∧ IsCompact (R : Set A)

  isValuationPair : IsValuationPair R

  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1

  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1

def denomIndex (a : A) : ℕ :=
  (R.toAddSubgroup.comap (AddMonoidHom.mulLeft a)).relIndex R.toAddSubgroup

def colLattice : Submodule R (m → A) := (intVectors R n).map (M.mulVecLin.restrictScalars R)

def preimageLattice : Submodule R (n → A) := (intVectors R m).comap (M.mulVecLin.restrictScalars R)

def unitaryLevel (J : Matrix n n A) : Subgroup (U J) :=
  ((congruenceGL (R ∙ (g : A)) id).subgroupOf (U J)).copy
      {k : U J | k.val ∈ intGL n R ∧ IsIntMatrix R (g⁻¹ • ((k.val : Matrix n n A) - 1))} <| by
    ext k
    change k.val ∈ intGL n R ∧ (∀ i j : n, (g⁻¹ • ((k.val : Matrix n n A) - 1)) i j ∈ R) ↔
      k.val ∈ intGL n R ∧ ∀ i j : n, ((k.val : Matrix n n A) - 1) i j ∈ R ∙ (g : A)

    simp only [Filling.mem_span_unit_iff, Matrix.smul_apply, Units.smul_def, smul_eq_mul]

def IsUnimodular (T : Matrix n n A) : Prop := Tᴴ = T ∧ ∃ u ∈ intGL n R, u.val = T

class Floors.IsHermitianUnit (J : Matrix n n A) : Prop where

  conjTranspose_eq : Jᴴ = J

  isUnit : IsUnit J

end New

end AdelicRingDefs

namespace New

section UnimodularForms

open Matrix BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

lemma _root_.Membership.mem.isIntMatrix (hk : k ∈ intGL n R) : IsIntMatrix R k.val := by sorry

lemma _root_.Membership.mem.isIntMatrix_inv (hk : k ∈ intGL n R) : IsIntMatrix R k⁻¹.val := by sorry

lemma mulVec_mem_intVectors_iff (hk : k ∈ intGL n R) {w : n → A} :
    k *ᵥ w ∈ intVectors R n ↔ w ∈ intVectors R n := by sorry

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

lemma IsIntMatrix.conjTranspose [IsStarStable R] (hM : IsIntMatrix R M) : IsIntMatrix R Mᴴ := by sorry

lemma mem_unitaryLevel_def :
    x ∈ unitaryLevel R u J ↔ x.val ∈ intGL n R ∧
      IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1)) := by sorry

lemma conj_mem_unitaryLevel {y : U J} (hy : y ∈ unitaryLevel R 1 J) (hx : x ∈ unitaryLevel R u J) :
    y * x * y⁻¹ ∈ unitaryLevel R u J := by sorry

lemma mem_besselU {x : T.G} :
    x ∈ T.besselU ↔
      ∀ i j : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex, level j ≤ level i →
        x.val i j =
          (1 : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) A) i j := by sorry

section

omit [StarRing A]

lemma IsIntMatrix.neg (hM : IsIntMatrix R M) : IsIntMatrix R (-M) := by sorry

lemma splitGram_mul_splitGram_eq_one {T' : 𝔰.Form A} (h_inv : T * T' = 1) :
    T.splitGram * T'.splitGram = 1 := by sorry

lemma IsIntMatrix.isInt_splitGram (hT : IsIntMatrix R T) : IsIntMatrix R T.splitGram := by sorry

end

lemma unitaryLevel_one : unitaryLevel R 1 J = (intGL n R).subgroupOf (U J) := by sorry

namespace IsUnimodular

lemma isIntMatrix (hJ : IsUnimodular R J) : IsIntMatrix R J := by sorry

lemma isUnit_det_and_isIntMatrix_inv (hJ : IsUnimodular R J) :
    IsUnit J.det ∧ IsIntMatrix R J⁻¹ := by sorry

lemma mem_unitaryLevel [IsStarStable R] (hJ : IsUnimodular R J) (hu : u.val ∈ R)
    (h_cong : IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1))) :
    x ∈ unitaryLevel R u J := by sorry

lemma splitGram (hT : IsUnimodular R T) : IsUnimodular R T.splitGram := by sorry

end IsUnimodular

end UnimodularForms

section ColumnLattices

open Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

open scoped Classical in

noncomputable def liftIntegralFn {B : Type*} (π : R → B) [Fintype m] :
    (Matrix m n B → ℂ) →ₗ[ℂ] Matrix m n A → ℂ :=
  IsLinearMap.mk'
    (fun (f : Matrix m n B → ℂ) (S : Matrix m n A) ↦
      if h : ∀ (i : m) (j : n), S i j ∈ R then f (of fun i j ↦ π ⟨S i j, h i j⟩) else 0)
    ⟨by aesop, by aesop⟩

lemma liftIntegralFn_map_subtype {B : Type*} (π : R → B) [Fintype m] (f : Matrix m n B → ℂ)
    (M₀ : Matrix m n R) : liftIntegralFn π f (M₀.map R.subtype) = f (M₀.map π) := by sorry

lemma liftIntegralFn_of_not_isIntMatrix {B : Type*} (π : R → B) [Fintype m]
    (f : Matrix m n B → ℂ) (hM : ¬IsIntMatrix R M) : liftIntegralFn π f M = 0 := by sorry

lemma isOpen_intVectors [TopologicalSpace A] (hR : IsOpen (R : Set A)) :
    IsOpen (intVectors R n : Set (n → A)) := by sorry

lemma colLattice_le {L : Submodule R (m → A)} (h_col : ∀ j : n, M.col j ∈ L) :
    colLattice R M ≤ L := by sorry

variable [DecidableEq n]

lemma IsIntMatrix.of_intGL_mul_mul [Fintype m] [DecidableEq m] {a : GL n A} {b : GL m A}
    (ha : a ∈ intGL n R) (hb : b ∈ intGL m R) (h_int : IsIntMatrix R (b.val * M * a.val)) :
    IsIntMatrix R M := by sorry

lemma liftIntegralFn_mul {B : Type*} [CommRing B] (π : R →+* B) [Fintype m] [DecidableEq m]
    (f : Matrix m n B → ℂ) (a : GL n R) (b : GL m R) :
    liftIntegralFn π f ((b.map R.subtype).val * M * (a.map R.subtype).val) =
      liftIntegralFn π (fun S : Matrix m n B ↦ f ((b.map π).val * S * (a.map π).val)) M := by sorry

omit [Fintype n] in
lemma single_mem_intVectors (j : n) : Pi.single j 1 ∈ intVectors R n := by sorry

lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M := by sorry

end ColumnLattices

end New

section ClimbStep

open Matrix Submodule Pi

lemma New.exists_mulVec_eq_of_annihilator {F ι α : Type*} [Field F] [Fintype ι] [Fintype α]
    (P P' : Matrix ι α F) (s s' : Set α) (X Y : α → F)
    (h_agree : ∀ l : ι → F,
      (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ* P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) :
    ∃ x y : α → F, P *ᵥ x = P' *ᵥ y ∧
      (∀ b : α, b ∉ s → x b = X b) ∧ ∀ b : α, b ∉ s' → y b = Y b := by sorry

end ClimbStep

end
