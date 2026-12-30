import Lib.General.Groups.CongruenceSubgroups

noncomputable section

namespace New

open Matrix Fin Finset IsLocalRing

structure Shape where

  ϱ : ℕ

  κ : Type

  [fintypeIndex : Fintype κ]
  [decEqIndex : DecidableEq κ]

  k₀ : κ

attribute [instance] Shape.fintypeIndex Shape.decEqIndex

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S : Type*} [Fintype S]
  {a b c : S → Type} (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*} [CommRing R'] (φ : R →+* R')

def kroneckerPi : Matrix (∀ s : S, a s) (∀ s : S, b s) R := of fun β α ↦ ∏ s : S, A s (β s) (α s)

lemma kroneckerPi_mul [DecidableEq S] [∀ s : S, Fintype (b s)]
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by sorry

@[simp]
lemma kroneckerPi_one [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by sorry

lemma kroneckerPi_map : kroneckerPi (fun s : S ↦ (A s).map φ) = (kroneckerPi A).map φ := by sorry

def wave (c : ℂ) : ℂ := Complex.exp (c - starRingEnd ℂ c)

@[simp]
lemma norm_wave (c : ℂ) : ‖wave c‖ = 1 := by sorry

abbrev SplitIndex (ϱ : ℕ) (μ : Type) : Type := Fin ϱ ⊕ μ ⊕ Fin ϱ

abbrev Shape.MiddleIndex : Type := 𝔰.κ ⊕ Unit

abbrev Shape.BesselIndex : Type := SplitIndex 𝔰.ϱ 𝔰.MiddleIndex

abbrev Shape.n : ℕ := 𝔰.ϱ + 1

abbrev Shape.indexX₀ (j : 𝔰.κ) : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inl j))

abbrev Shape.z : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inr ()))

abbrev Shape.top : Fin (𝔰.ϱ + 1) := last 𝔰.ϱ

abbrev Shape.Form (R : Type*) : Type _ := Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R

abbrev Shape.k : ℕ := Fintype.card 𝔰.κ

abbrev Shape.r : ℕ := Fintype.card 𝔰.BesselIndex

def BesselIndex.level {ϱ : ℕ} {μ : Type} : SplitIndex ϱ μ → ℕ :=
  (fun a ↦ a) ⊕ᵥ ((fun _ ↦ ϱ) ⊕ᵥ fun a ↦ 2 * ϱ - a)

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

@[match_pattern]
abbrev eStar {μ : Type} {ϱ : ℕ} (a : Fin ϱ) : SplitIndex ϱ μ := Sum.inr (Sum.inr a)

abbrev Floors.hyperbolicGram {μ : Type*} (σ : Type*) [DecidableEq σ] (T : Matrix μ μ R) :
    Matrix (σ ⊕ μ ⊕ σ) (σ ⊕ μ ⊕ σ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (T.fromBlocks 0 0 0)

def Shape.besselFrame : Fin (𝔰.ϱ + 1) → 𝔰.BesselIndex := snoc Sum.inl 𝔰.z

def Shape.middleGram (N : R) : 𝔰.Form R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)

variable {𝔰} (T : 𝔰.Form R)

def Shape.Form.splitGram : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R := Floors.hyperbolicGram (Fin 𝔰.ϱ) T

def parabolic : Subgroup (GL n R) where
  carrier := {g : GL n R | g.val.BlockTriangular lev}
  mul_mem' := BlockTriangular.mul
  one_mem' := blockTriangular_one
  inv_mem' := by simp_all [blockTriangular_inv_of_blockTriangular]

def blockHom (a : α) : parabolic (R := R) lev →* GL {i : n // lev i = a} R :=
  MonoidHom.toHomUnits
    { toFun g := g.val.val.toSquareBlock lev a
      map_one' := toBlock_one_self _
      map_mul' g h := by

        ext i j
        refine sum_congr_set {x : n | lev x = a} _ _ (fun _ _ ↦ rfl) fun x hx ↦ ?_
        grind [@g.property i x, @h.property x j, not_lt] }

open scoped Classical in

def agreeWithOneOn (r : n → n → Prop) (R : Type*) [CommRing R]
    (h_split : ∀ i k j : n, r i j → r i k ∨ r k j) : Subgroup (GL n R) :=
  Subgroup.ofDiv {u : GL n R | ∀ i j : n, r i j → u i j = (1 : Matrix n n R) i j} ⟨1, by simp⟩ <| by

    intro x hx y hy i j hij
    have hy_inv : y⁻¹ ∈ parabolic fun k : n ↦ if r i k then 0 else 1 := by
      refine (parabolic _).inv_mem fun a b hab ↦ ?_
      obtain ⟨hib, hia⟩ : r i b ∧ ¬ r i a := by grind
      have hab_ne : a ≠ b := fun h_eq ↦ hia (by rwa [h_eq])
      exact (hy a b ((h_split i a b hib).resolve_left hia)).trans (one_apply_ne hab_ne)
    have h_term : ∀ k : n, x.val i k * y⁻¹.val k j = y.val i k * y⁻¹.val k j := fun k ↦ by
      by_cases hik : r i k
      · rw [hx i k hik, hy i k hik]
      · have h_zero : y⁻¹.val k j = 0 := hy_inv (by simp [hik, hij])
        rw [h_zero, mul_zero, mul_zero]
    calc (x.val * y⁻¹.val) i j = ∑ k : n, y.val i k * y⁻¹.val k j :=
          sum_congr rfl fun k _ ↦ h_term k
      _ = (y.val * y⁻¹.val) i j := rfl
      _ = (1 : Matrix n n R) i j := by rw [y.mul_inv]

abbrev unitriangular (R : Type*) [CommRing R] : Subgroup (GL n R) :=
  agreeWithOneOn (fun i j : n ↦ lev i ≥ lev j) R fun i k _ hij ↦
    (le_total (lev k) (lev i)).imp_right hij.trans

lemma mem_agreeWithOneOn {r : n → n → Prop} {h_split : ∀ i k j : n, r i j → r i k ∨ r k j}
    {x : GL n R} :
    x ∈ agreeWithOneOn r R h_split ↔ ∀ a b : n, r a b → x a b = (1 : Matrix n n R) a b := by sorry

attribute [simp] mem_agreeWithOneOn

lemma conj_mem_unitriangular {lev : n → α} {u d : GL n R} (hd : d.val.BlockTriangular lev)
    (hu : u ∈ unitriangular lev R) :
    d⁻¹ * u * d ∈ unitriangular lev R := by sorry

lemma det_eq_one_of_unitriangular {lev : n → α} {Z : Matrix n n R}
    (hZ : ∀ a b : n, lev b ≤ lev a → Z a b = (1 : Matrix n n R) a b) :
    Z.det = 1 := by sorry

def leadingMinor {i : ℕ} (Z : Matrix (Fin i) (Fin i) R) (l : Fin (i + 1)) : R :=
  (Z.submatrix (castLE l.is_le) (castLE l.is_le)).det

variable [StarRing R] (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R)

abbrev Filling.scaleAt {μ : Type*} [DecidableEq μ] (p : R) (k₀ : μ) : Matrix μ μ R :=
  diagonal fun j : μ ↦ if j = k₀ then p else 1

abbrev frameImage : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) R := γ.submatrix id 𝔰.besselFrame

def Shape.Form.frameGram : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  (T.splitGram * γ).submatrix 𝔰.besselFrame 𝔰.besselFrame

abbrev Shape.Form.G : Subgroup (GL 𝔰.BesselIndex R) := U T.splitGram

variable {T}

def frameMatrix (γ : T.G) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  γ.val.val.submatrix 𝔰.besselFrame 𝔰.besselFrame

def Shape.Form.besselU : Subgroup T.G := (unitriangular BesselIndex.level R).subgroupOf T.G

def Shape.Form.besselFixer : Subgroup T.G :=
  (agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ j ∈ Set.range 𝔰.besselFrame) R
    fun _ _ _ hj ↦ Or.inr hj).subgroupOf T.G

def Shape.Form.besselU0 : Subgroup T.G := T.besselU ⊓ T.besselFixer

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram besselU besselFixer besselU0)

variable {k : ℕ} (W : Type) [CommRing W] [IsLocalRing W] (τ : Fin k → ℕ)

def levi : Subgroup (GL (Fin k) W) :=
  (agreeWithOneOn (fun i j : Fin k ↦ τ i ≠ τ j) W fun _ l _ hij ↦
      (hij.ne_or_ne (τ l)).imp_right Ne.symm).copy
      {g : GL (Fin k) W | ∀ i j : Fin k, τ i ≠ τ j → g i j = 0} <| by
    ext g
    simp +contextual [ne_of_apply_ne τ]

def parahoric : Subgroup (GL (Fin k) W) :=
  (parabolic (OrderDual.toDual ∘ τ)).comap (GeneralLinearGroup.map (residue W))

end New

end
