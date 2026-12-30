import Lib.LocalGL.Iwahori.QuadraticRelation
import Lib.Shimura.HeckeTower.Model

open NumberField Matrix Polynomial Submodule Set Subgroup Valued

namespace New.Variety

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} {𝔑 : 𝓞 E}
  {W : Type} [AddCommGroup W] [Module ℂ W]

structure IsTestVector (𝔑 : 𝓞 E) (π : Representation ℂ (GL (Fin a) (𝔸f E)) W) (v : W)
    (w₀ w₁ : SplitFinPlace E) {J : Subgroup (GL (Fin a) (LocField w₀.val))} (χ : J →* ℂ) :
    Prop where

  place_ne : w₀.val ≠ w₁.val

  notMem_star_fst : 𝔑 ∉ (star w₀.val).asIdeal

  mem_snd : 𝔑 ∈ w₁.val.asIdeal

  notMem_star_snd : 𝔑 ∉ (star w₁.val).asIdeal

  level_le : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₀) ≤ J

  le_localIntGL : J ≤ localIntGL (Fin a) w₀.val

  isCuspidalType : IsCuspidalType J χ

  level_le_proIwahori : (levelGU (Fin a) 𝔑).comap (conjAtSplit w₁) ≤ proIwahori

  ne_zero : v ≠ 0

  isEigenvector : v ∈ levelSpace (π.comp (conjAtSplit w₀)) J χ

  fixed : v ∈ levelSpace (π.comp (conjAtSplit w₁)) (localIntGL (Fin a) w₁.val)

lemma exists_local_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} {J : Subgroup (GL (Fin a) (LocField w.val))} {z : GL (Fin a) (𝔸f E)}
    (hJ : J ≤ localIntGL (Fin a) w.val) (χ : J →* ℂ)
    (hχ : ∀ g : GL (Fin a) (LocField w.val), conjAtSplit w g ∈ levelGU (Fin a) 𝔑 →
      ∃ hg : g ∈ J, χ ⟨g, hg⟩ = 1)
    (hw : 𝔑 ∉ (star w.val).asIdeal) (t : GL (Fin a) (LocField w.val))
    (hz : ∀ g : GL (Fin a) (𝔸f E), Commute g z) (hzt : z * conjAtSplit w t ∈ GUPlus E (Fin a)) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ spanOn ℂ (range fun j : J ↦ conjAtSplit w j * (z * conjAtSplit w t)) ∧
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) J χ ∧
      ∀ {x : W} (T : Module.End ℂ W) (y : W),
        (∀ j : J, T (π (conjAtSplit w (j.val * t)) x) = χ j • y) →
          (T * π z⁻¹) (π.asAlgebraHom b x) = y := by sorry

lemma dominant_doubleCoset_mul {w : SplitFinPlace E} {t s : Fin a → (LocField w.val)ˣ}
    (ht : t ∈ dominantTorus) (hs : s ∈ dominantTorus) (k l k' l' : proIwahori) :
    ∃ k'' l'' : proIwahori,
      k.val * diagGL t * l.val * (k'.val * diagGL s * l'.val) =
        k''.val * diagGL (t * s) * l''.val := by sorry

def strictlyDominantAt (w : SplitFinPlace E) : Set (GL (Fin a) (𝔸f E)) :=
  {g : GL (Fin a) (𝔸f E) | ∃ s : Fin a → (LocField w.val)ˣ, StrictMono (fun i ↦ v (s i).val) ∧
    ∃ k l : proIwahori, dualComponent w g = k.val * diagGL s * l.val}

lemma mul_mem_strictlyDominantAt {w : SplitFinPlace E} {g g' : GL (Fin a) (𝔸f E)}
    (hg : g ∈ strictlyDominantAt w) (hg' : g' ∈ strictlyDominantAt w) :
    g * g' ∈ strictlyDominantAt w := by sorry

lemma isRegularHecke_of_strictlyDominantAt {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) :
    IsRegularHecke f := by sorry

lemma isRegularHecke_pow_succ_of_strictlyDominantAt {w : SplitFinPlace E}
    (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) {f : heckeAlgebra (Fin a) ℂ 𝔑}
    (hf : f.val ∈ spanOn ℂ (strictlyDominantAt w)) (m : ℕ) :
    IsRegularHecke (f ^ (m + 1)) := by sorry

lemma exists_iwahori_hecke_element (π : Representation ℂ (GL (Fin a) (𝔸f E)) W)
    {w : SplitFinPlace E} (hw : 𝔑 ∉ (star w.val).asIdeal)
    (h_lev : (levelGU (Fin a) 𝔑).comap (conjAtSplit w) ≤ proIwahori) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑,
      b.val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w) proIwahori 1 ∧
      (∀ x ∈ levelSpace (π.comp (conjAtSplit w)) proIwahori, x ≠ 0 → π.asAlgebraHom b x ≠ 0) ∧
      ∀ c ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w).ker).carrier,
        Commute c b.val ∧ b.val * c ∈ spanOn ℂ (strictlyDominantAt w) := by sorry

private lemma asAlgebraHom_mem_levelSpace_of_mem_levelSpace
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} (f : heckeAlgebra (Fin a) ℂ 𝔑) {x : W}
    (hx : x ∈ levelSpace π (levelGU (Fin a) 𝔑)) :
    π.asAlgebraHom f.val x ∈ levelSpace π (levelGU (Fin a) 𝔑) := by sorry

theorem exists_test_function {w₀ w₁ : SplitFinPlace E}
    {J : Subgroup (GL (Fin a) (LocField w₀.val))} {χ : J →* ℂ}
    {π : Representation ℂ (GL (Fin a) (𝔸f E)) W} {φ : W}
    (hφ_lev : φ ∈ levelSpace π (levelGU (Fin a) 𝔑)) (hφ_test : IsTestVector 𝔑 π φ w₀ w₁ χ)
    {c : heckeAlgebra (Fin a) ℂ 𝔑}
    (hc : c.val ∈ spanOn ℂ (GU E (Fin a) ⊓ (dualComponent w₁).ker).carrier)
    (hcφ : π.asAlgebraHom c φ = φ) :
    ∃ b : heckeAlgebra (Fin a) ℂ 𝔑, ∀ m : ℕ,
      π.asAlgebraHom ((b * c) ^ m).val φ ≠ 0 ∧
      IsRegularHecke ((b * c) ^ (m + 1)) ∧
      ((b * c) ^ (m + 1)).val ∈ fixedToEigen (levelGU (Fin a) 𝔑) (conjAtSplit w₀) J χ := by sorry

end New.Variety
