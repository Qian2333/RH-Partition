import Lib.Weil.DualPair.ShortIsotropicVectors
import Lib.Weil.DualPair.ThetaLiftConvergence

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

noncomputable abbrev Space.rankOneMaps (S : Space E n s) (d : Matrix n' p E) (c : Matrix n q E) :
    Matrix (n' × n) (p × q) E :=
  d ⊗ₖ (cᴴ * S.J)ᵀ

structure IsShortPair (g : G E s) (h : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ)
    (Ψ : (n' × n → 𝔸f E) → ℂ) (d : Matrix n' p E) (c : Matrix n q E) (x y t : ℝ) : Prop where

  short_target : ∀ i : p, d.col i ∈ (T.move h).latticeBall x

  short_source : ∀ j : q, c.col j ∈ (S.move g).latticeBall y

  mul_le : x * y ≤ t

  isotropic : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0

  invariant : ∀ (z : Matrix n' q E) (f : 𝒮 (S.hom T)),
    ℓ (ϱ (S.hom T) (matrixToVec (T.ratMap S (z * cᴴ * S.J))) f) = ℓ f

  ne_zero_or_mean_eq_zero :
    (∀ u : n' × n → 𝔸f E, Ψ u ≠ 0 →
      ((T.coordMatrix h d).map snd)ᴴ * (vecToMatrix u * (S.coordMatrix g c).map snd) ≠ 0) ∨
    ∀ f : 𝒮 (S.hom T),
      (S.hom T).subspaceMean (Submodule.span E (Set.range (S.rankOneMaps d c).col))
        (fun u : n' × n → 𝔸 E ↦ ℓ (ϱ (S.hom T) u f)) = 0

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {R : Type*} [CommRing R] [Nontrivial R]
  [Fintype p] [WeilData E] [Fintype q]

section ShortPair

variable {S : Space E n s} {T : Space E n' s'} {g : G E s} {h : G E s'} {d : Matrix n' p E}
  {c : Matrix n q E}

omit [WeilData E] [Fintype q] in

lemma Space.move_vecAtPoint_col (j : q) :
    (S.move g).vecAtPoint (c.col j) = (S.coordMatrix g c).col j := by sorry

omit [WeilData E] in

lemma Space.mem_adelicPoints_span_col_iff (g : G E s) (u : n → 𝔸 E) :
    u ∈ S.adelicPoints (Submodule.span E (Set.range c.col)) ↔
      ∃ w : q → 𝔸 E, g.adeleMatrix *ᵥ S.coordMatrix g c *ᵥ w = u := by sorry

omit [WeilData E] [Fintype p] [Fintype q] in

lemma coordMatrix_rankOneMaps :
    (S.hom T).coordMatrix (onHom (g, h)) (S.rankOneMaps d c) =
      shiftMatrix s (T.coordMatrix h d) (S.coordMatrix g c) := by sorry

omit [WeilData E] [Fintype p] [Fintype q] in

lemma col_rankOneMaps_mem_latticeBall {i : p} {j : q} {x y : ℝ}
    (hd : d.col i ∈ (T.move h).latticeBall x) (hc : c.col j ∈ (S.move g).latticeBall y) :
    (S.rankOneMaps d c).col (i, j) ∈ ((S.hom T).move (onHom (g, h))).latticeBall (x * y) := by sorry

omit [WeilData E] in

lemma isotropic_span_rankOneMaps (h_iso : dᴴ * T.J * d = 0 ∨ cᴴ * S.J * c = 0) :
    ∀ γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
    ∀ η ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col),
      star γ ⬝ᵥ (S.hom T).J *ᵥ η = 0 := by sorry

omit [WeilData E] in

lemma mem_span_rankOneMaps_iff {d : Matrix n' n' E} (hd : IsUnit d) {c : Matrix n q E}
    (γ : n' × n → E) :
    γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col) ↔
      ∃ z : Matrix n' q E, matrixToVec (z * (cᴴ * S.J)) = γ := by sorry

lemma IsShortPair.invariant_span {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ} {Ψ : (n' × n → 𝔸f E) → ℂ} {x y t : ℝ}
    (h_pair : IsShortPair g h ℓ Ψ d c x y t) :
    ∀ γ ∈ Submodule.span E (Set.range (S.rankOneMaps d c).col), ∀ f : 𝒮 (S.hom T),
      ℓ (ϱ (S.hom T) ((S.hom T).vecAtPoint γ) f) = ℓ f := by sorry

end ShortPair

lemma exists_norm_schrodingerOp_le_of_isShortPair {S : Space E n s} {T : Space E n' s'}
    (a b : AutChar E) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    (Ψ : (n' × n → 𝔸f E) → ℂ) [IsSchwartzBruhat P Ψ] {f₀ : 𝒮 (S.hom T)}
    (hf₀ : f₀ ∈ finitePart (S.hom T)) (l : ℕ) (p q : Type) [Fintype p] [Fintype q] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : G E s) (h : G E s') (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ) (d : Matrix n' p E) (c : Matrix n q E)
        (x y t : ℝ),
      IsShortPair g h ℓ Ψ d c x y t →
      ∀ v : fockSpace (realSigns E (homSigns s s')), fockMoment l v ≠ ⊤ →
      ‖ℓ (pairWeil S T a b (g, h) (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ f₀)))‖ ≤
        C * ‖ℓ ∘L pairWeil S T a b (g, h)‖ * |t| ^ l * (fockMoment l v).toReal := by sorry

lemma exists_norm_pairWeil_schrodingerOp_mul_pow_le {S : Space E n s} {T : Space E n' s'}
    (a b : AutChar E) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [IsSchwartzBruhat P Ψ] {f₀ : 𝒮 (S.hom T)} (hf₀ : f₀ ∈ finitePart (S.hom T)) (N A : ℕ)
    (Y Z : ℝ) :
    ∃ C : ℝ, ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (h : G E s')
        (ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ) (ρ H : ℝ),
      fockMoment (N + A) v ≠ ⊤ → 1 ≤ ρ → 0 < H →
      (∀ f : 𝒮 (S.hom T), ‖ℓ (pairWeil S T a b (g, h) f)‖ ≤ Y * ‖f‖ * (ρ * H) ^ A) →
      (2 < H → ∃ (d : Matrix n' p E) (c : Matrix n q E) (x y : ℝ),
        IsShortPair g h ℓ Ψ d c x y (Z * ρ * (2 / H))) →
      ‖ℓ (pairWeil S T a b (g, h) (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ f₀)))‖ *
        H ^ N ≤ C * (fockMoment (N + A) v).toReal * ρ ^ (N + 2 * A) := by sorry

lemma pairTheta_decay_of_onto (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (φ : 𝔸f E →+* R) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    (h_onto : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map φ)ᵀ) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (k : G E s'),
      fockMoment M v ≠ ⊤ →
      ‖pairTheta S T a b (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
          (g, k)‖ * T.height k ^ N ≤
        C * (fockMoment M v).toReal * S.height g ^ B := by sorry

lemma pairTheta_decay_of_injective (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (φ : 𝔸f E →+* R) {P : Set (FinPlace E)} (hP : Set.IsConjDisjoint P)
    {Ψ : (n' × n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat P Ψ)
    (h_inj : ∀ y : n' × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map φ)) (N : ℕ) :
    ∃ (B M : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (k : G E s'),
      fockMoment M v ≠ ⊤ →
      ‖pairTheta S T a b (integrated (S.hom T) v (schrodingerOp (S.hom T) P Ψ (vacElem (S.hom T))))
          (g, k)‖ * S.height g ^ N ≤
        C * (fockMoment M v).toReal * T.height k ^ B := by sorry

end KernelDecay

section ModularDataDecay

open Rows NumberField Function Matrix Fock Space IsLocalRing

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E)

noncomputable def Rows.modulusResidue {w : FinPlace E} (h : w ∈ 𝔪.places) :
    𝔪.ResidueRing →+* ResField w :=
  Ideal.Quotient.lift 𝔪.ideal (algebraMap (𝓞 E) (ResField w)) fun _ hx ↦
    algebraMap_ResField_eq_zero.2 (h hx)

@[simp]
lemma Rows.modulusResidue_reduction {w : FinPlace E} (h : w ∈ 𝔪.places) (x : Ô E) :
    modulusResidue 𝔪 h (𝔪.reduction x) = reduceAt w x := by sorry

end

variable {E n n' : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')

omit [DecidableEq n'] in

lemma Rows.isPrimitiveMatrix_of_liftFn_ne_zero {ι : Type*} {Ψ : (ι → 𝔪.ResidueRing) → ℂ}
    (e : Matrix n' n ι) (h_inv : ∀ y : ι → 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv (e.map y))
    ⦃w : FinPlace E⦄ ⦃x : ι → 𝔸f E⦄ (hw : w ∈ 𝔪.places) (h_ne : 𝔪.liftFn Ψ x ≠ 0) :
    IsPrimitiveMatrix (LocInt w).toSubring ((e.map x).map (evalAt w)) := by sorry

lemma Space.height_sum_le (g : G E s) (h : G E s') :
    (S.sum T).height (G.sum (g, h)) ≤ S.height g * T.height h := by sorry

variable [WeilData E]

lemma modDatum_eq_sum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))) :
    modDatum S T 𝔪 Ψ v = ∑ x : Matrix n' n 𝔪.ResidueRing,
      Ψ x • modDatum S T 𝔪 (Pi.single x 1) v := by sorry

lemma pairTheta_modDatum_decay (a b : AutChar E) {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}
    (h_ne : Nonempty 𝔪.places) (hΨ : Ψ.support ⊆ {y : Matrix n' n 𝔪.ResidueRing | HasLeftInv y})
    (M : ℕ) :
    ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (h : G E s') (g : G E s),
      fockMoment N v ≠ ⊤ →
      ‖pairTheta S T a b (modDatum S T 𝔪 Ψ v) (g, h)‖ * S.height g ^ M ≤
        C * (fockMoment N v).toReal * T.height h ^ B := by sorry

lemma pairTheta_modDatum_decay_of_rightInv (a b : AutChar E) {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}
    (h_ne : Nonempty 𝔪.places) (hΨ : Ψ.support ⊆ {y : Matrix n' n 𝔪.ResidueRing | HasLeftInv yᵀ})
    (M : ℕ) :
    ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace (realSigns E (homSigns s s'))) (g : G E s) (h : G E s'),
      fockMoment N v ≠ ⊤ →
      ‖pairTheta S T a b (modDatum S T 𝔪 Ψ v) (g, h)‖ * T.height h ^ M ≤
        C * (fockMoment N v).toReal * S.height g ^ B := by sorry

end ModularDataDecay

end New

end
