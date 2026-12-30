import Lib.General.Algebra.SeriesBounds
import Lib.LocalGL.SphericalChainLemma
import New.Congruences.GaloisRepresentations.SelmerHypotheses

section DeterminantBound

open Module Matrix Finset Real NormedField Submodule MvPolynomial

lemma New.Selmer.exists_integral_combination_norm_ge {ℓ : ℕ} [ThePrime ℓ] {m : ℕ}
    (l : Fin m → Fin m → PadicAlgCl ℓ) :
    ∃ d : Fin m → PadicAlgCl ℓ, (∀ p : Fin m, ‖d p‖ ≤ 1) ∧
      ∀ k : Fin m, ‖l k k‖ ≤ ‖∑ p : Fin m, l p k * d p‖ := by sorry

lemma New.Selmer.exists_diagonal_mem_norm_ge {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Basis (Fin m) ℂ Z) {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ιℓ.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (diagonal (l k)) ∈ Good) :
    ∃ μ : Fin m → ℂ, Matrix.toLin b b (diagonal μ) ∈ Good ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by sorry

lemma New.Selmer.pow_finrank_le_nnnorm_det {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (Λ : Module.End ℂ Z) (c : PadicAlgCl ℓ)
    {ε : NNReal} (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ε ≤ ‖c * ιℓ μ‖₊) :
    ε ^ finrank ℂ Z ≤ ‖c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ)‖₊ := by sorry

end DeterminantBound

namespace New.Selmer

section HeckeString

open Matrix Polynomial Fintype GaloisRep ComplexOrder IsUltrametricDist NormedField Patching

variable {ℓ : ℕ} [ThePrime ℓ]

lemma norm_coeff_lt_one_of_mul_monic {Q R : (PadicAlgCl ℓ)[X]} (hR : R.Monic)
    (h_lt : ∀ i : ℕ, ‖(Q * R).coeff i‖ < 1) (i : ℕ) :
    ‖Q.coeff i‖ < 1 := by sorry

lemma norm_eval_one_lt_one {Q : (PadicAlgCl ℓ)[X]} (h_lt : ∀ i : ℕ, ‖Q.coeff i‖ < 1) :
    ‖Q.eval 1‖ < 1 := by sorry

lemma exists_integral_multiple_eval_one {A A' B C : (PadicAlgCl ℓ)[X]} (hB : B.Monic)
    (hC : ∀ i : ℕ, ‖C.coeff i‖ ≤ 1) (hAB : ∀ i : ℕ, ‖(A * B - C).coeff i‖ < 1)
    (hA'B : ∀ i : ℕ, ‖C.coeff i - (A' * B).coeff i‖ < 1) (hA'_one : 1 ≤ ‖eval 1 A'‖) :
    ∃ e : (intQpBar ℓ)[X], A ∣ e.map (intQpBar ℓ).subtype ∧ e.eval 1 = 1 := by sorry

lemma exists_one_le_nnnorm_one_sub_pow_mul_root {p : (PadicAlgCl ℓ)[X]} (hp : p ≠ 0)
    {y : PadicAlgCl ℓ} (hy : ∀ j ∈ Set.Icc 1 p.natDegree, ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ μ ∈ p.roots, 1 ≤ ‖1 - y ^ i * μ‖₊ := by sorry

lemma exists_eventually_one_le_norm_eval_charpoly {P : Parameters} {D : Data P} {n : Type*}
    [Fintype n] [DecidableEq n] {T : AbsGal D → Matrix n n (PadicAlgCl ℓ)} (hT : Continuous T)
    (δ : ℕ → AbsGal D) {y : PadicAlgCl ℓ} {A : Matrix n n (PadicAlgCl ℓ)}
    (hTδ : ∀ i : ℕ, T (δ i) = y ^ i • A) (hy : ∀ j ∈ Set.Icc 1 (4 * card n + 2), ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ᶠ φ : AbsGal D in nhds (δ i), 1 ≤ ‖(T φ).charpoly.eval 1‖ := by sorry

lemma norm_coeff_comp_sub_charpoly_smul_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (PadicAlgCl ℓ)} {H : (PadicAlgCl ℓ)[X]} {u : PadicAlgCl ℓ} (hu : ‖u‖ = 1)
    {i : ℕ} (h_lt : ‖(M.charpoly - H).coeff i‖ < 1) :
    ‖(C (u ^ card n) * H.comp (C u⁻¹ * X) - (u • M).charpoly).coeff i‖ < 1 := by sorry

lemma normalizingAvatar_eq_of_isFrob [PadicIso ℓ] {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    {s : AbsGal D} (hs_inv : IsFrob A w.q s⁻¹) :
    (normalizingAvatar O s).val = ιℓ (O.charW.frobValue r w)⁻¹ := by sorry

variable {P : Parameters} {D : Data P} {r n : Type} [Fintype n] [DecidableEq n] [PadicIso ℓ]
  [Fintype r] [DecidableEq r] [Nonempty n]

lemma isRoot_hecke_chain {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    {w : FinPlace D.E} {hw : star w ≠ w} {S : ℂ[X]} {i : ℕ} (hℓ : ↑ℓ ∉ w.asIdeal)
    (hS : HasHeckePolyAt f.val w hw S) (hi : i < O.rankDiff) :
    S.IsRoot (O.charW.frobValue r w * w.q ^ i) := by sorry

lemma prod_X_sub_C_dvd_comp_of_hasHeckePolyAt {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    (y : FrobeniusDatum D.E) {hw : star y.place ≠ y.place} {H : ℂ[X]} (hℓ : ↑ℓ ∉ y.place.asIdeal)
    (hH : HasHeckePolyAt f.val y.place hw H) :
    ∏ i ∈ Finset.range O.rankDiff, (X - C (y.place.q ^ i : ℂ)) ∣
      H.comp (C (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ * X) := by sorry

lemma eventually_exists_hasRootChain {O : DescentPair D.E r n}
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
    (h_one : ∀ g : Gal(Ω/D.E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1)
    (h_charpoly_int : ∀ (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.galRep g).val.charpoly.coeff i‖ ≤ 1) :
    ∀ᶠ y : FrobeniusDatum D.E in mostFrobenii D.E, ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖eval 1 S‖ →

      (∀ i : ℕ,
        ‖(normalisedRep O x.galRep y.frob).val.charpoly.coeff i -
          (S * ∏ j ∈ Finset.range O.rankDiff,
            (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ j))).coeff i‖ < 1) →
      ∃ e : EllAdicIntegers[X],
        HasRootChain (x.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
          (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
        e.eval 1 = 1 := by sorry

end HeckeString

section HeckeStableSubspaces

open Patching LevelPlaces.LevelForm Submodule

lemma orthogonal_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Zᗮ ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule := by sorry

lemma le_of_isotypic_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z N : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS X).invtSubmodule)
    (h_iso : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), ∀ v : O.FormV, v ∈ Z →
      v.toSmoothForm ∈ x.val ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := by sorry

end HeckeStableSubspaces

end New.Selmer
