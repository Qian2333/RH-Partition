import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.General.LinearAlgebra.MatrixNormBounds
import Lib.General.NumberTheory.CoefficientRings
import Lib.PadicComparison.Descent.TestCategory

noncomputable section

section SemisimpleReps

open Matrix Submodule Fintype ConjAct IsArtinianRing Set Algebra Pi Units LinearMap

namespace New

variable {k G H n N B : Type} [Field k] [Group G] [Fintype n] [DecidableEq n] [Fintype N]
  [DecidableEq N] {m : ℕ} {d : Fin m → ℕ}
  {r : G →* GL n k} [∀ i, NeZero (d i)]

abbrev PiMatrix (k : Type*) (d : Fin m → ℕ) : Type _ := ∀ i : Fin m,
  Matrix (Fin (d i)) (Fin (d i)) k

@[simps!]
def blockDiagonalAlgHom {R o : Type*} {m : o → Type} [CommRing R] [DecidableEq o] [Fintype o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] :
    (∀ i : o, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i : o, m i) (Σ i : o, m i) R :=
  AlgHom.mk'
    { toFun := blockDiagonal'
      map_one' := by simp
      map_mul' := by simp [Pi.mul_def]
      map_zero' := by simp
      map_add' := by simp }
    (by simp)

abbrev piMatrixUnit (i : Fin m) (a b : Fin (d i) := 0) : PiMatrix k d :=
  Pi.single i (Matrix.single a b 1)

lemma sum_piMatrixUnit : ∑ i : Fin m, ∑ a : Fin (d i), (piMatrixUnit i a a : PiMatrix k d) = 1 := by sorry

lemma exists_mul_mul_eq_of_rank_le {A : Matrix N N k} {A' : Matrix n n k} (h : A'.rank ≤ A.rank) :
    ∃ (U : Matrix N n k) (U' : Matrix n N k), U' * A * U = A' := by sorry

variable {p : Matrix n n k} (f : PiMatrix k d →ₐ[k] Matrix N N k)
  (f' : PiMatrix k d →ₐ[k] Matrix n n k) [Ring B] [Group H] [Algebra k B] [Module.Finite k B]
  (ρ : G →* B)

lemma eq_zero_iff_trace_eq_zero_of_isIdempotentElem [CharZero k] [IsAlgClosed k]
    (hp : IsIdempotentElem p) :
    p = 0 ↔ p.trace = 0 := by sorry

lemma trace_of_idempotent [CharZero k] [IsAlgClosed k] (hp : IsIdempotentElem p) :
    p.trace = p.rank ∧ (p = 0 ↔ p.trace = 0) := by sorry

attribute [local ext] ext_linearMap

omit [Module.Finite k B] in
lemma isIdempotentElem_map_piMatrixUnit (f : PiMatrix k d →ₐ[k] B) (i : Fin m) :
    IsIdempotentElem (f (piMatrixUnit i)) := by sorry

omit [∀ i, NeZero (d i)] in

lemma IsTraceNondeg.of_span_piMatrix [CharZero k] [IsAlgClosed k]
    {s : G → PiMatrix k d} (s_span : span k (Set.range s) = ⊤) (hr : ∀ g : G, f' (s g) = r g) :
    IsTraceNondeg r := by sorry

lemma exists_rep_of_trace [CharZero k] [IsAlgClosed k]
    {s : G →* PiMatrix k d} (h_span : span k (Set.range s) = ⊤)
    (τ : PiMatrix k d →ₗ[k] k) (h_comm : ∀ x y : PiMatrix k d, τ (x * y) = τ (y * x))
    (h_nat : ∀ i : Fin m, ∃ c : ℕ, τ (piMatrixUnit i) = c) (h_one : τ 1 = Fintype.card n) :
    ∃ r : G →* GL n k, IsTraceNondeg r ∧ ∀ g : G, (r g).val.trace = τ (s g) := by sorry

def intertwiner (U : Fin m → Matrix N n k) : Matrix N n k :=
  ∑ i : Fin m, ∑ a : Fin (d i), f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 a)

lemma intertwiner_mul_map_piMatrixUnit (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    intertwiner f f' U * f' (piMatrixUnit i a b) =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by sorry

lemma map_piMatrixUnit_mul_intertwiner (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    f (piMatrixUnit i a b) * intertwiner f f' U =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by sorry

lemma intertwiner_mul_piMatrixUnit (U : Fin m → Matrix N n k) (i : Fin m) (a b : Fin (d i)) :
    intertwiner f f' U * f' (piMatrixUnit i a b) =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) ∧
    f (piMatrixUnit i a b) * intertwiner f f' U =
      f (piMatrixUnit i a) * U i * f' (piMatrixUnit i 0 b) := by sorry

lemma mul_intertwiner (U : Fin m → Matrix N n k) (z : PiMatrix k d) :
    f z * intertwiner f f' U = intertwiner f f' U * f' z := by sorry

lemma exists_piMatrix_retract
    (h_rank : ∀ i : Fin m, (f' (piMatrixUnit i)).rank ≤ (f (piMatrixUnit i)).rank) :
    ∃ (P : Matrix N n k) (Q : Matrix n N k), Q * P = 1 ∧ ∀ z : PiMatrix k d,
      f z * P = P * f' z := by sorry

variable [IsAlgClosed k]

variable (k) in

def HasSemiprimeSpan : Prop := ∀ x ∈ span k (Set.range ρ), (∀ g : G, x * ρ g * x = 0) → x = 0

lemma exists_wedderburn [CharZero k] (f : H →* G) (h_semiprime : HasSemiprimeSpan k ρ)
    (h_normal : f.range.Normal) :
    ∃ (b : ℕ) (d : Fin b → ℕ) (_ : ∀ i : Fin b, NeZero (d i))
      (s : H →* PiMatrix k d) (F : PiMatrix k d →ₐ[k] B),
      (∀ i : Fin b, F (piMatrixUnit i) ≠ 0) ∧
      span k (Set.range s) = ⊤ ∧
      ∀ g : H, F (s g) = ρ (f g) := by sorry

lemma IsTraceNondeg.hasSemiprimeSpan (h : IsTraceNondeg r) :
    HasSemiprimeSpan k ((coeHom (Matrix n n k)).comp r) := by sorry

lemma IsTraceNondeg.comp [CharZero k]
    (h : IsTraceNondeg r) (f : H →* G) (h_normal : f.range.Normal) :
    IsTraceNondeg (r.comp f) := by sorry

lemma IsTraceNondeg.exists_conj_of_trace_eq [CharZero k]
    (hr : IsTraceNondeg r) (φ : B →ₐ[k] Matrix n n k)
    (hρ : HasSemiprimeSpan k ρ) (h_trace : ∀ g : G, (r g).val.trace = (φ (ρ g)).trace) :
    ∃ P : GL n k, ∀ g : G, (r g).val * P = P * φ (ρ g) := by sorry

omit [IsAlgClosed k] in

lemma IsTraceNondeg.continuous_of_trace [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace G] [IsTopologicalGroup G] (h : IsTraceNondeg r)
    (h_trace : Continuous fun g : G ↦ (r g).val.trace) :
    Continuous r := by sorry

end New

end SemisimpleReps

section CharacterCancellation

open Matrix Submodule Pi Fintype Function

variable {k G m n t : Type} [Field k] [Group G] [Fintype m] [DecidableEq m] [Fintype n] [Fintype t]
  (μ : G →* kˣ) (R : G →* GL m k)

noncomputable abbrev New.twistByChar : G →* GL m k :=
  MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp smul_mul_smul))

lemma New.IsTraceNondeg.twist {R : G →* GL m k} (h : IsTraceNondeg R) (μ : G →* kˣ) :
    IsTraceNondeg (twistByChar μ R) := by sorry

lemma New.IsTraceNondeg.exists_cancel_chars [DecidableEq n] [CharZero k] [IsAlgClosed k]
    (h_card : card m = card n + card t) {r : Fin 2 → G →* GL m k}
    (h_nondeg : ∀ i : Fin 2, IsTraceNondeg (r i))
    {ψ : Fin 2 → t → G →* kˣ} (h_ne : ∀ i j : t, ψ 0 i ≠ ψ 1 j) {T : G → k}
    (h_trace : ∀ (i : Fin 2) (g : G), (r i g).val.trace = T g + ∑ j : t, (ψ i j g).val) :
    ∃ s : G →* GL n k, IsTraceNondeg s ∧ ∀ g : G, T g = (s g).val.trace := by sorry

end CharacterCancellation

namespace New

open Matrix Filter Set Prod IntermediateField InfiniteGalois Units CoeffRing

variable {ℓ : ℕ} [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G] {O : CoeffRing ℓ}

def Selmer.IsLatticeIn (r : G →* GL n (PadicAlgCl ℓ)) (u : G →* Matrix n n O) : Prop :=
  ∃ P : GL n (PadicAlgCl ℓ), ∀ g : G, ↑(P⁻¹ * r g * P) = (u g).map O.val.val

variable {r : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O}

lemma Selmer.IsLatticeIn.charpoly_eq_map (h_lattice : IsLatticeIn r u) (g : G) :
    (r g).val.charpoly = (u g).charpoly.map O.val.val := by sorry

lemma eventually_exists_isLatticeIn [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hr : Continuous r) :
    ∀ᶠ O : CoeffRing ℓ in atTop, ∃ u : G →* Matrix n n O, Selmer.IsLatticeIn r u := by sorry

end New

end
