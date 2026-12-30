import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.Weil.DualPair.KernelDecay
import Lib.Weil.DualPair.KernelLaws

namespace New

section LevelModulus

open Matrix NumberField Ideal IsPrime Set Finset Rows

variable {E : Type} [Field E] [NumberField E] {ι : Type*} [Fintype ι] {u : ι → FinPlace E}

lemma Rows.prod_places_le_iff {w : FinPlace E} :
    ∏ i : ι, (u i).asIdeal ≤ w.asIdeal ↔ ∃ i : ι, u i = w := by sorry

variable [IsCMField E] (S : LevelPlaces E)

noncomputable def LevelPlaces.levelModulus (c : ℕ) (b := true) : Modulus E where
  ideal :=
    (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
      if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1
  ne_bot := by simp [← absNorm_eq_zero_iff, prod_eq_zero_iff, ite_eq_iff]
  not_le_star := by

    obtain ⟨-, h_conj⟩ := S.apart
    have h_place : ∀ w : FinPlace E,
        (∏ i : S.ChosenIndex, (S.chosenPlace i).1) ^ c *
          (if b then ∏ i : S.TwistIndex, (S.twistPlace i).1 else 1) ≤ w.asIdeal →
          ∃ i : S.ChosenIndex ⊕ S.TwistIndex, (S.chosenPlace ⊕ᵥ S.twistPlace) i = w := fun w hw ↦ by
      rw [Sum.exists]
      exact (w.isPrime.mul_le.1 hw).imp (fun h ↦ prod_places_le_iff.1 (w.isPrime.le_of_pow_le h))
        fun h ↦ prod_places_le_iff.1 (by cases b <;> simp_all [w.isPrime.ne_top])
    intro w hw hw'
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (h_place w hw) (h_place (star w) hw')
    exact h_conj i j (by rw [hi, hj])

lemma LevelPlaces.ideal_levelModulus_one :
    (S.levelModulus 1).ideal =
      ∏ i : S.ChosenIndex ⊕ S.TwistIndex, ((S.chosenPlace ⊕ᵥ S.twistPlace) i).asIdeal := by sorry

lemma LevelPlaces.ideal_levelModulus_one_false :
    (S.levelModulus 1 false).ideal = ∏ i : S.ChosenIndex, (S.chosenPlace i).asIdeal := by sorry

variable {S}

lemma Rows.places_levelModulus {c : ℕ} [NeZero c] :
    (S.levelModulus c).places = Set.range (S.chosenPlace ⊕ᵥ S.twistPlace) := by sorry

noncomputable abbrev Rows.levelResidueAt {c : ℕ} [NeZero c] (i : S.ChosenIndex ⊕ S.TwistIndex) :
    (S.levelModulus c).ResidueRing →+* ResField ((S.chosenPlace ⊕ᵥ S.twistPlace) i) :=
  modulusResidue (S.levelModulus c) (places_levelModulus.ge ⟨i, rfl⟩)

lemma Modulus.mem_places_of_ideal_eq_prod {𝔪 : Modulus E}
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) (i : ι) : u i ∈ 𝔪.places := by sorry

lemma Modulus.matrix_eq_iff_map_modulusResidue_eq {𝔪 : Modulus E} (hu : u.Injective)
    (h𝔪 : 𝔪.ideal = ∏ i : ι, (u i).asIdeal) {a b : Type*} {x y : Matrix a b 𝔪.ResidueRing} :
    x = y ↔
      ∀ i : ι,
        x.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) =
          y.map (modulusResidue 𝔪 (mem_places_of_ideal_eq_prod h𝔪 i)) := by sorry

end LevelModulus

section ResidueDataApi

open Matrix Set Valued Rows Modulus NumberField

section

variable {n n' E : Type} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E}

@[simp]
lemma Rows.reductionGL_map_modulusResidue (𝔪 : Modulus E) {w : FinPlace E} (h : w ∈ 𝔪.places)
    (k : stdLevel E n) :
    (reductionGL 𝔪 k).val.map (modulusResidue 𝔪 h) = (stdLevel.reduceAt w k).val := by sorry

omit [DecidableEq n] [DecidableEq n'] in

lemma Rows.liftFn_eq_residueDatum {𝔪 : Modulus E} (h_places : places 𝔪 = range w)
    (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) :
    𝔪.liftFn
        ((fun T : Matrix n' n 𝔪.ResidueRing ↦
            f fun i : ι ↦ T.map (modulusResidue 𝔪 (h_places.ge ⟨i, rfl⟩))) ∘
          vecToMatrix (m := n) (m' := n')) =
      residueDatum w f := by sorry

open Space stdLattice Ideal

lemma exists_modulus_places_eq (hw : ∀ i j : ι, star (w i) ≠ w j) :
    ∃ 𝔪 : Modulus E,
      places 𝔪 = range w ∧ (Finset.univ.inf fun i : ι ↦ (w i).asIdeal) ≤ 𝔪.ideal := by sorry

end

open Space stdLattice Ideal

variable {n n' E : Type} [Field E] [CMType E] {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
  (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ) [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {x : n' × n → 𝔸f E} {𝔪 : Modulus E} [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (V : Space E n s) (V' : Space E n' s')

omit [WeilData E] in

lemma isSchwartzBruhat_residueDatum (hw : ∀ i j : ι, star (w i) ≠ w j) :
    IsSchwartzBruhat (range w) (residueDatum w f) := by sorry

@[simp↓]
lemma modDatum_vacVector (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    modDatum V V' 𝔪 Ψ Fock.vacVector =
      schrodingerOp (V.hom V') 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix))
        (Space.vacElem (V.hom V')) := by sorry

lemma exists_rho_finVec_vacElem_eq_sum_modDatum {g : 𝓞 E} (h_ideal : 𝔪.ideal = span {star g})
    (hx : ∀ i : n' × n, algebraMap E (𝔸f E) g * x i ∈ Ô E) :
    ∃ z : Matrix n' n 𝔪.ResidueRing → 𝔸f E,
      (V.hom V').ϱ (finVec x) (Space.vacElem (V.hom V')) =
        ∑ T : Matrix n' n 𝔪.ResidueRing,
          selfDualAddChar E (z T) • modDatum V V' 𝔪 (Pi.single T 1) Fock.vacVector := by sorry

end ResidueDataApi

end New

section PositiveDegreeDescent

open Polynomial Finset Ideal Quotient PiTensorProduct

lemma New.GaloisRep.aeval_prod_eq_zero_of_mul_pow {K Z : Type*} {n : ℕ} [Field K] [Ring Z]
    [Algebra K Z] {α a : Fin n → K} (S T : Z) (hT : aeval T (∏ i : Fin n, (X - C (a i))) = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i : Fin n, (X - C (α i))) = 0 := by sorry

lemma New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow {K A : Type*} {n : ℕ} [Field K] [Ring A]
    {g : K →+* A} {α a : Fin n → K} {S T : A} (hS_comm : ∀ c : K, Commute (g c) S)
    (hT_comm : ∀ c : K, Commute (g c) T) (hT : (∏ i : Fin n, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), (∏ i : Fin n, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i : Fin n, (X - C (α i))).eval₂ g S = 0 := by sorry

end PositiveDegreeDescent
