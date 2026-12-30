import Lib.Base

noncomputable section

section Defs

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

def borelMul (b : Φ × ℕ × ℕ → R) (y : m × ℕ → R) (x : m × ℕ) : R :=
  ∑ i ∈ range (x.snd + 1), y (x.fst, i) * b (c x.fst, i, x.snd)

def diagramWeight : Φ × ℕ →₀ ℕ :=
  ∑ τ : Φ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1

variable (m R)

abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

abbrev Tableau (N : ℕ) (k : ℕ → ℕ) : Type := ∀ h : Fin N, Fin (k h) → Fin h → m

variable {m} {h N : ℕ} {k : ℕ → ℕ}

def jet : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  (basisMonomials σ R).constr ℕ fun d ↦ (d.prod fun _ j ↦ j !) • MvPowerSeries.coeff d

@[local simp]
def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (jet R).compl₂ (coeToMvPowerSeries.algHom R).toLinearMap

def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

def nabla (l : Φ × ℕ →₀ ℕ) : Submodule R (MatrixPoly m R) :=

  (aeval (borelMul c (C ∘ X (R := R)) X)).toLinearMap.eqLocus
    ((l.prod fun p j ↦ X (R := R) (p.fst, p.snd, p.snd) ^ j) • (aeval X).toLinearMap)

def tableauPoly (e : σ → m) (T : Tableau σ N k) : MatrixPoly m R :=
  ∏ h : Fin N, ∏ j : Fin (k h), minor (m := m) R (e ∘ T h j)

def GL.alternant (x : Fin N → ℂ) (l : ℕ → ℕ) : ℂ :=
  if l N = 0 then det (of fun i j ↦ x i ^ (l j.rev + j)) else 0

def IsTableauBasis (s : Finset (Tableau m N k)) : Prop :=

  (∀ (R : Type) [CommRing R],
    let v (T : Tableau m N k) := tableauPoly R id T
    LinearIndepOn R v s ∧ ∀ T : Tableau m N k, v T ∈ Submodule.span R (v '' s)) ∧

  ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h

lemma IsTableauBasis.linearIndepOn {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] :
    LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)) := by sorry

lemma IsTableauBasis.mem_span {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] (T : Tableau m N k) :
    tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))) := by sorry

lemma IsTableauBasis.weyl_character_formula {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ) :
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h := by sorry

lemma IsTableauBasis.of_linearIndepOn_of_mem_span_of_character {s : Finset (Tableau m N k)}
    (h_indep : ∀ (R : Type) [CommRing R],
      LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)))
    (h_span : ∀ (R : Type) [CommRing R] (T : Tableau m N k),
      tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))))
    (h_char : ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
      (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) *
          GL.alternant (x ∘ e) 0 =
        GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h) :
    IsTableauBasis s := by sorry

def BasisTableau (m : Type) [DecidableEq m] (N : ℕ) (k : ℕ → ℕ) : Type :=
  {T : Tableau m N k // T ∈ (Classical.epsilon IsTableauBasis : Finset (Tableau m N k))}
deriving Fintype, DecidableEq

abbrev rankAt : ℕ := Fintype.card (n τ)

abbrev GL.rowEquivFin : n τ ≃ Fin (Fintype.card (n τ)) := Fintype.equivFin (n τ)

abbrev WeylIndexFamily : Type := ∀ τ : Φ, BasisTableau (n τ) (rankAt n τ) (κ τ)

abbrev WeylIndex (n : Type) [Fintype n] [DecidableEq n] (κ : Φ → ℕ → ℕ) :
    Type := WeylIndexFamily (fun _ : Φ ↦ n) κ

abbrev nablaFamily : Submodule R (MatrixPoly (Sigma n) R) :=
  nabla R (fst (β := n)) (diagramWeight (rankAt n) κ)

def nablaBasis (i : WeylIndexFamily n κ) : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, tableauPoly (m := Σ τ : Φ, n τ) R (Sigma.mk τ) (i τ).1

def highestPoly (N : Φ → ℕ) : MatrixPoly ((τ : Φ) × Fin (N τ)) R :=
  ∏ τ : Φ,
    tableauPoly R (Sigma.mk τ) (fun h _ ↦ Fin.castLE h.is_le' : Tableau (Fin (N τ)) (N τ) (κ τ))

def detPow : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, minor (m := Σ τ : Φ, n τ) R (fun a ↦ ⟨τ, (Fintype.equivFin (n τ)).symm a⟩) ^ e τ

def GL.genericMatrixAt : Matrix (n τ) (n τ) (MvPolynomial ((τ : Φ) × n τ × n τ) R) :=
  of fun a b ↦ X (R := R) (σ := Σ τ : Φ, n τ × n τ) ⟨τ, a, b⟩

def hookNumber (N : Φ → ℕ) : ℤ := fockPairing ℤ (highestPoly ℤ κ N) (highestPoly ℤ κ N)

def schurDetExp : ℕ := if rankAt n τ < rankAt n' τ then κ τ (rankAt n τ) else 0

@[grind]
def FitsRanks : Prop :=
  ∀ τ : Φ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ h = 0

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

def rowSubst (z : (τ : Φ) → Matrix (n' τ) (n τ) R) :
    MatrixPoly (Σ τ : Φ, n' τ) R →ₐ[R] MatrixPoly (Σ τ : Φ, n τ) R :=
  aeval fun x ↦ ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • X (⟨x.fst.fst, a⟩, x.snd)

def permArray (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ) : R :=
  if e x.fst.fst x.fst.snd = x.snd then (1 : R) else 0

instance : CoeOut (∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (∀ τ : Φ, n τ → ℕ) := ⟨(· · ·)⟩

abbrev GL.nablaCombination : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  Fintype.linearCombination R (nablaBasis R n κ)

abbrev GL.evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    MvPolynomial ((τ : Φ) × n τ × n τ) R →+* R :=
  MvPolynomial.eval (R := R) fun x : Σ τ : Φ, n τ × n τ ↦ z x.fst x.snd.fst x.snd.snd

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] in
@[simp]
lemma GL.genericMatrixAt_map_evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    (genericMatrixAt R n τ).map (evalMatrix z) = z τ := by sorry

@[local simp↓ low]
lemma jet_eq_sum :
    jet R f F = ∑ d ∈ f.support, f.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff d := by sorry

lemma jet_monomial :
    jet R (monomial α a) F = a * (α.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff α := by sorry

private lemma prod_factorial_add_single (d : σ →₀ ℕ) (i : σ) :
    ((d + Finsupp.single i 1).prod fun (_k : σ) (j : ℕ) ↦ (j ! : R)) =
      ((d i : R) + 1) * d.prod fun (_k : σ) (j : ℕ) ↦ (j ! : R) := by sorry

@[local simp↓]
lemma jet_mul_X : jet R (f * X i) F = jet R f (F.pderiv i) := by sorry

lemma fockPairing_monomial :
    fockPairing R (monomial α a) g = α.prod (fun (_k : σ) (j : ℕ) ↦ j !) * (a * g.coeff α) := by sorry

lemma fockPairing_C : fockPairing R (C a) g = a * constantCoeff g := by sorry

lemma fockPairing_mul_X : fockPairing R (f * X i) g = fockPairing R f (pderiv i g) := by sorry

def schur (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R :=
  of (invFun
    (Fintype.linearCombination R fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) ∘
      rowSubst z ∘ nablaBasis R n' κ)

lemma sum_schur_smul_eq_rowSubst_of_exists (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ)
    (h_coords : ∃ w : WeylIndexFamily n κ → R,
      ∑ j : WeylIndexFamily n κ, w j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) := by sorry

def tableauWeight {κ : Φ → ℕ → ℕ} (i : WeylIndexFamily n κ) (τ : Φ) (a : n τ) : ℕ :=
  ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s : Fin h | (i τ).val h j s = a}

variable (n)

def weylKernel : MatrixPoly ((τ : Φ) × n τ) R :=
  rowSubst (fun τ ↦ of fun i a ↦ y (⟨τ, a⟩, i.val)) (highestPoly R κ (rankAt n))

def weylGram : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ :=
  of (invFun (GL.nablaCombination (R := ℤ) κ) ∘
    invFun (GL.nablaCombination (R := MatrixPoly (Σ τ : Φ, n τ) ℤ) κ) (weylKernel n κ X))

lemma sum_weylGram_smul_eq_weylKernel_of_exists {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (n : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] (κ : Φ → ℕ → ℕ)
    (h_indep : LinearIndependent (MatrixPoly (Σ τ : Φ, n τ) ℤ)
      (nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ))
    (h_coords : ∃ G : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      ∑ i : WeylIndexFamily n κ, (∑ j : WeylIndexFamily n κ, G i j • nablaBasis ℤ n κ j) •
        nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ i = weylKernel n κ X) :
    ∑ i : WeylIndexFamily n κ, (∑ j : WeylIndexFamily n κ, weylGram n κ i j • nablaBasis ℤ n κ j) •
        nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ i = weylKernel n κ X := by sorry

variable {n} in

abbrev weylGramOver {κ : Φ → ℕ → ℕ} : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R :=
  (weylGram n κ).map (Int.cast : ℤ → R)

def toPoly : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  GL.nablaCombination κ ∘ₗ ((weylGram n κ).map (Int.cast : ℤ → R)).mulVecLin

def weylEval (i : WeylIndexFamily n κ) : R := (nablaBasis R n κ i).eval y

variable [Fintype m] (z : Matrix m σ R) {R' : Type _} [CommRing R'] [Fintype σ] [DecidableEq σ]

def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval fun s ↦ ∑ t : m, z t s • X t

lemma pderiv_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (i : m) :
    (linSubst z p).pderiv i = ∑ a : σ, z i a • linSubst z (p.pderiv a) := by sorry

lemma fockPairing_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial m R) (g : MvPolynomial σ R) :
    fockPairing R f (linSubst z g) = fockPairing R (linSubst zᵀ f) g := by sorry

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

variable (σ) in

abbrev Monomials : Type := ↥((univ : Finset σ).finsuppAntidiag a)

omit [DecidableEq σ] in

lemma linSubst_eq_bind₁ : linSubst A = bind₁ Aᵀ.toMvPolynomial := by sorry

@[simp]
lemma linSubst_one : linSubst 1 f = f := by sorry

omit [DecidableEq σ] in
lemma linSubst_mul : linSubst (A * B) f = linSubst A (linSubst B f) := by sorry

omit [DecidableEq σ] in
lemma map_linSubst :
    MvPolynomial.map ψ (linSubst A f) = linSubst (A.map ψ) (MvPolynomial.map ψ f) := by sorry

variable {a f} {S : Type _} [Fintype S] [DecidableEq S] (α : Monomials σ a)

lemma Monomials.degree_eq : α.val.degree = a := by sorry

lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a := by sorry

lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) :
    ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f := by sorry

def symPowMatrix (a : ℕ) : Matrix σ σ R →* Matrix (Monomials σ a) (Monomials σ a) R where
  toFun A := of fun β α ↦ (linSubst A (monomial α.1 1)).coeff β.1
  map_one' := by simp [eq_comm, one_apply, ← ext_iff]
  map_mul' A B := by
    ext β α

    show (linSubst (A * B) (monomial α.1 1)).coeff β.1 = _
    rw [linSubst_mul, ← sum_monomials_eq_of_isHomogeneous (α.isHomogeneous_linSubst B)]
    simp [mul_comm, Matrix.mul_apply]

def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ where
  toFun β := equivFunOnFinite.symm fun x ↦ (β x.2).1 x.1
  inj' :=
    id fun β β' h ↦ by
      ext s t
      exact DFunLike.congr_fun h (t, s)

def polyOfCoeffs : ((S → Monomials σ a) → R) →ₗ[R] MvPolynomial (σ × S) R :=
  ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ LinearMap.proj β

lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ := by sorry

end New

end Defs

section Nabla

open Finset MvPolynomial Matrix Sigma SetLike

namespace New

variable {σ : Type} {Φ m : Type} {R S : Type}
  {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S]
  {c : m → Φ} (φ : R →+* S) (p q : MvPolynomial σ R) {n n' : Φ → Type _}
  {n'' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) {f : MatrixPoly m R}

lemma mem_nabla :
    f ∈ nabla R c l ↔
      ∀ (S : Type) [CommRing S] [Algebra R S] (b : Φ × ℕ × ℕ → S) (y : m × ℕ → S),
        aeval (borelMul c b y) f =
          (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.fst, p.snd, p.snd) ^ k) * aeval y f := by sorry

instance : SetLike.GradedMonoid (nabla R c) := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["Φ", "m", "R", "inst._@.Lib.GLn.SchurModule.Basic.3242489145._hygCtx._hyg.20", "c"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

lemma minor_mem_nabla {h : ℕ} {τ : Φ} {I : Fin h → m} (hI : ∀ s : Fin h, c (I s) = τ) :
    minor R I ∈ nabla R c (∑ i ∈ range h, Finsupp.single (τ, i) 1) := by sorry

omit [∀ τ : Φ, Fintype (n' τ)] in

lemma rowSubst_mem_nabla {f : MatrixPoly ((τ : Φ) × n' τ) R} (hf : f ∈ nabla R fst l) :
    rowSubst z f ∈ nabla R fst l := by sorry

lemma rowSubst_rowSubst (z' : (τ : Φ) → Matrix (n'' τ) (n' τ) R)
    (f : MatrixPoly ((τ : Φ) × n'' τ) R) :
    rowSubst z (rowSubst (n' := n'') z' f) = rowSubst (fun τ : Φ ↦ z' τ * z τ) f := by sorry

@[simp]
lemma rowSubst_one [∀ τ : Φ, DecidableEq (n τ)] (f : MatrixPoly (Sigma n) R) :
    rowSubst (fun τ : Φ ↦ (1 : Matrix (n τ) (n τ) R)) f = f := by sorry

lemma fockPairing_eq_sum : fockPairing R p q =
    ∑ d ∈ p.support, p.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R)) * q.coeff d := by sorry

lemma fockPairing_comm : fockPairing R p q = fockPairing R q p := by sorry

lemma map_jet (F : MvPowerSeries σ R) :
    φ (jet R p F) = jet S (MvPolynomial.map φ p) (MvPowerSeries.map φ F) := by sorry

lemma map_fockPairing :
    φ (fockPairing R p q) = fockPairing S (MvPolynomial.map φ p) (MvPolynomial.map φ q) := by sorry

lemma fockPairing_rowSubst [∀ τ : Φ, DecidableEq (n τ)] (p : MatrixPoly ((τ : Φ) × n' τ) R) :
    ∀ q : MvPolynomial (((τ : Φ) × n τ) × ℕ) R,
      fockPairing R (rowSubst z p) q = fockPairing R p (rowSubst (fun τ : Φ ↦ (z τ)ᵀ) q) := by sorry

variable [Fintype Φ] {N : Φ → ℕ} {κ κ' : Φ → ℕ → ℕ} {p}

lemma fockPairing_star_self_pos [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsDomain R]
    (hp : p ≠ 0) :
    0 < fockPairing R (MvPolynomial.map (starRingEnd R) p) p := by sorry

lemma diagramWeight_apply (τ : Φ) (i : ℕ) : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ) := by sorry

lemma diagramWeight_add : diagramWeight N (κ + κ') = diagramWeight N κ + diagramWeight N κ' := by sorry

@[simp]
lemma map_nablaBasis [∀ τ : Φ, DecidableEq (n τ)] (i : WeylIndexFamily n κ) :
    MvPolynomial.map φ (nablaBasis R n κ i) = nablaBasis S n κ i := by sorry

@[simp]
lemma map_highestPoly : MvPolynomial.map φ (highestPoly R κ N) = highestPoly S κ N := by sorry

@[simp]
lemma map_detPow (e : Φ → ℕ) : MvPolynomial.map φ (detPow R n e) = detPow S n e := by sorry

@[simp]
lemma detPow_zero : detPow R n 0 = 1 := by sorry

end New

end Nabla

end
