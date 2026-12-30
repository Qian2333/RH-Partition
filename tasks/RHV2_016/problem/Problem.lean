import Lib.Base

noncomputable section

section CompositionChain

variable {R n : Type _} [CommRing R] [Fintype n] [DecidableEq n]

def New.compUpTo {M : ℕ → Type _} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => LinearMap.id
  | j + 1 => L j ∘ₗ compUpTo L j

section

variable {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
  (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1))

lemma New.compUpTo_zero_apply (x : M 0) : compUpTo L 0 x = x := by sorry

lemma New.compUpTo_succ_apply (j : ℕ) (x : M 0) : compUpTo L (j + 1) x = L j (compUpTo L j x) := by sorry

end

open Matrix MulAction

lemma New.exists_GL_smul_single {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by sorry

lemma New.index_stabilizer_GL_vector {F : Type*} [Field F] [Finite F] {u : n → F} (hu : u ≠ 0) :
    (stabilizer (GL n F) u).index = Nat.card F ^ Fintype.card n - 1 := by sorry

end CompositionChain

section TensorChain

open TensorProduct LinearMap Finset

variable (S : ℕ → Type)
  {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (S j)] [∀ j : ℕ, Module ℂ (S j)]
  [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module ℂ (M j)]
  (b : ∀ j : ℕ, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1)) (t : ∀ j : ℕ, S j →ₗ[ℂ] S j) (f : ∀ j : ℕ, S j)

def New.TensorChain : ℕ → ModuleCat ℂ
  | 0 => ModuleCat.of ℂ ℂ
  | j + 1 => ModuleCat.of ℂ (S j ⊗[ℂ] TensorChain j)

namespace New.TensorChain

variable {S}

def pure (j : ℕ) : TensorChain S j :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) (f i)) j (1 : ℂ)

lemma pure_zero : pure f 0 = (1 : ℂ) := by sorry

lemma pure_succ (j : ℕ) : pure f (j + 1) = f j ⊗ₜ[ℂ] pure f j := by sorry

def liftInPairs (i : ℕ) : S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] M (2 * i) →ₗ[ℂ] M (2 * (i + 1)) :=
  lift ((llcomp ℂ (M (2 * i)) (M (2 * i + 1)) (M (2 * i + 1 + 1))).compl₁₂ (b (2 * i + 1))
    (b (2 * i))).flip

def lift (x : M 0) : ∀ j : ℕ, TensorChain S j →ₗ[ℂ] M j
  | 0 => toSpanSingleton ℂ (M 0) x
  | j + 1 => TensorProduct.lift ((b j).compl₂ (lift x j))

lemma lift_zero_apply (x : M 0) (c : ℂ) : lift b x 0 c = c • x := by sorry

lemma lift_succ_tmul (x : M 0) (j : ℕ) (s : S j) (z : TensorChain S j) :
    lift b x (j + 1) (s ⊗ₜ[ℂ] z) = b j s (lift b x j z) := by sorry

@[simp] lemma lift_pure (x : M 0) (j : ℕ) :
    lift b x j (pure f j) = compUpTo (fun i : ℕ ↦ b i (f i)) j x := by sorry

lemma lift_sub (x y : M 0) (m : ℕ) (s : TensorChain S m) :
    lift b (x - y) m s = lift b x m s - lift b y m s := by sorry

def map : (j : ℕ) → TensorChain S j →ₗ[ℂ] TensorChain S j :=
  lift (M := fun i : ℕ ↦ TensorChain S i)
    (fun i : ℕ ↦ TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i) (1 : ℂ)

@[simp] lemma map_pure (j : ℕ) : map t j (pure f j) = pure (fun i : ℕ ↦ t i (f i)) j := by sorry

lemma pure_smul {g : ∀ j : ℕ, S j} (c : ℕ → ℂ) (m : ℕ) (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    pure g m = (∏ j ∈ range m, c j) • pure f m := by sorry

@[congr] lemma pure_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    pure g m = pure h m := by sorry

lemma pure_sum {Y : ℕ → Type*} [∀ j : ℕ, Fintype (Y j)] (g : ∀ j : ℕ, Y j → S j) {n : ℕ}
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    pure (fun j : ℕ ↦ ∑ a : Y j, g j a) n = ∑ y : (∀ i : Fin n, Y i), pure (F y) n := by sorry

lemma liftInPairs_tmul (i : ℕ) (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ s') y = b (2 * i + 1) s' (b (2 * i) s y) := by sorry

lemma compUpTo_liftInPairs_tmul (p : ℕ) (x : M 0) :
    compUpTo (M := fun i : ℕ ↦ M (2 * i))
        (fun i : ℕ ↦ liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x =
      compUpTo (fun j : ℕ ↦ b j (f j)) (2 * p) x := by sorry

def ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) : TensorChain S (2 * p) :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S (2 * i))
    (fun i : ℕ ↦ liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
      (fun j : ℕ ↦ TensorProduct.mk ℂ (S j) (TensorChain S j)) i (τ i)) p (1 : ℂ)

lemma lift_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs τ p) =
      compUpTo (M := fun i : ℕ ↦ M (2 * i)) (fun i : ℕ ↦ liftInPairs b i (τ i)) p x := by sorry

lemma map_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) :
    map t (2 * p) (ofPairs τ p) =
      ofPairs (fun i : ℕ ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by sorry

end New.TensorChain

end TensorChain

section TensorSeparation

open LinearMap TensorProduct Module

variable {k U V W : Type*} [AddCommGroup U] [AddCommGroup V]

lemma New.tensor_eq_zero_of_separating {R : Type*} {ι : Sort*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Module R U] [Module R V] [IsTorsionFree R V] {f : ι → Dual R U}
    (hf : ∀ {a : U}, (∀ i : ι, f i a = 0) → a = 0) (Z : U ⊗[R] V)
    (hZ : ∀ i : ι, lift (lsmul R V ∘ₗ f i) Z = 0) :
    Z = 0 := by sorry

end TensorSeparation

end
