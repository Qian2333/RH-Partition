import Mathlib.LinearAlgebra.Projectivization.Basic
import Lib.Weil.Construction.FiniteMultiplier
import Lib.Weil.Unramified.HeckeGL

namespace New.SiegelWeil

open NumberField Matrix WithZero Valued IsLocalRing

section NeighbourVector

variable {E n : Type*} [Field E] [NumberField E] {w : FinPlace E}

lemma mem_Ô_of_eq_zero_of_ne {s : 𝔸f E} (h_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (h_le : v (s w) ≤ 1) : s ∈ Ô E := by sorry

lemma singleAdele_mem_Ô {a : LocField w} (ha : v a ≤ 1) : singleAdele w a ∈ Ô E := by sorry

lemma singleAdele_one_mul (s : 𝔸f E) : singleAdele w 1 * s = singleAdele w (s w) := by sorry

lemma single_mem_stdLattice [Fintype n] [DecidableEq n] {a : 𝔸f E} (ha : a ∈ Ô E) (k : n) :
    Pi.single k a ∈ stdLattice E n := by sorry

lemma star_dotProduct_apply [IsCMField E] [Fintype n] (x z : n → 𝔸f E) (u : FinPlace E) :
    (star x ⬝ᵥ z) u = ∑ j : n, star (x j) u * z j u := by sorry

structure IsNeighbourVector [IsCMField E] [Fintype n] (w : FinPlace E) (x : n → 𝔸f E) : Prop where

  eq_zero_of_ne (j : n) : ∀ u : FinPlace E, u ≠ w → x j u = 0

  v_le (j : n) : v (x j w) ≤ exp 1

  exists_v_eq : ∃ k : n, v (x k w) = exp 1

  norm_mem : star x ⬝ᵥ x ∈ Ô E

structure MapsNeighbour [IsCMField E] [Fintype n] [DecidableEq n] (ρ : Gf E n) (x : n → 𝔸f E) :
    Prop where

  mulVec_mem_of_dot_mem :
    ∀ z ∈ stdLattice E n, star x ⬝ᵥ z ∈ Ô E → ρ.val.val *ᵥ z ∈ stdLattice E n

  mulVec_mem : ρ.val.val *ᵥ x ∈ stdLattice E n

noncomputable def polarResidue (s : LocField w) : ResField w :=
  residueOrZero ((uniformizer w).val * s)

def neighbourResidues [IsCMField E] (w : FinPlace E) : Set (ResField w) :=
  {r : ResField w | ∃ s : 𝔸f E, (∀ u : FinPlace E, u ≠ w → s u = 0) ∧ v (s w) ≤ exp 1 ∧
    s + star s ∈ Ô E ∧ r = polarResidue (s w)}

lemma uniformizer_mul_mem {s : LocField w} (hs : v s ≤ exp 1) :
    (uniformizer w).val * s ∈ LocInt w := by sorry

lemma polarResidue_eq_residue {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = residue (LocInt w) ⟨(uniformizer w).val * s, uniformizer_mul_mem hs⟩ := by sorry

lemma polarResidue_eq_zero_iff {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = 0 ↔ v s ≤ 1 := by sorry

lemma v_add_mul_le {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) (c : LocInt w) :
    v (s + c * s') ≤ exp 1 := by sorry

lemma residue_eq_zero_iff_v_ne_one (a : LocInt w) :
    residue (LocInt w) a = 0 ↔ v (a : LocField w) ≠ 1 := by sorry

lemma polarResidue_add_mul {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) : polarResidue (s + (c : LocField w) * s') =
      polarResidue s + residue (LocInt w) c * polarResidue s' := by sorry

lemma polarResidue_eq_mul_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) :
    polarResidue s = residue (LocInt w) c * polarResidue s' ↔ v (s - c * s') ≤ 1 := by sorry

lemma polarResidue_eq_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) :
    polarResidue s = polarResidue s' ↔ v (s - s') ≤ 1 := by sorry

variable [IsCMField E]

lemma card_neighbourResidues_le_one (hw : w.IsSplit) : Nat.card (neighbourResidues w) ≤ 1 := by sorry

lemma mem_Ô_of_add_mul_mem {d y s t : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs : s + star s ∈ Ô E) (ht : t + star t ∈ Ô E)
    (h_mem : s + y * t ∈ Ô E) : t ∈ Ô E := by sorry

lemma polarResidue_eq_of_add_mul_eq {d y s s' t t' : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (hs'_supp : ∀ u : FinPlace E, u ≠ w → s' u = 0) (ht_supp : ∀ u : FinPlace E, u ≠ w → t u = 0)
    (ht'_supp : ∀ u : FinPlace E, u ≠ w → t' u = 0) (hs_le : v (s w) ≤ exp 1)
    (hs'_le : v (s' w) ≤ exp 1) (ht_le : v (t w) ≤ exp 1) (ht'_le : v (t' w) ≤ exp 1)
    (hs_trace : s + star s ∈ Ô E) (hs'_trace : s' + star s' ∈ Ô E)
    (ht_trace : t + star t ∈ Ô E) (ht'_trace : t' + star t' ∈ Ô E)
    (h_res : polarResidue (s w + y w * t w) = polarResidue (s' w + y w * t' w)) :
    polarResidue (t w) = polarResidue (t' w) := by sorry

lemma card_neighbourResidues_sq_le [HasPrimitiveRoot5040 E] :
    Nat.card (neighbourResidues w) ^ 2 ≤ w.q := by sorry

variable [Fintype n] {x b : n → 𝔸f E}

lemma IsNeighbourVector.polarResidue_ne_zero (hx : IsNeighbourVector w x) :
    (fun j : n ↦ polarResidue (x j w)) ≠ 0 := by sorry

noncomputable def IsNeighbourVector.line (hx : IsNeighbourVector w x) :
    Projectivization (ResField w) (n → ResField w) :=
  Projectivization.mk (ResField w) (fun j : n ↦ polarResidue (x j w)) hx.polarResidue_ne_zero

lemma IsNeighbourVector.smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1) :
    IsNeighbourVector w (singleAdele w c • x) := by sorry

lemma IsNeighbourVector.exists_smul_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_line : hb.line = hx.line) :
    ∃ c : LocField w, v c = 1 ∧ singleAdele w c • x - b ∈ stdLattice E n := by sorry

lemma IsNeighbourVector.star_dotProduct_sub_eq_zero_of_ne (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (u : FinPlace E) (hu : u ≠ w) : (star b ⬝ᵥ (x - b)) u = 0 := by sorry

lemma IsNeighbourVector.v_star_dotProduct_le (hb : IsNeighbourVector w b) {z : n → 𝔸f E}
    (hz : z ∈ stdLattice E n) : v ((star b ⬝ᵥ z) w) ≤ exp 1 := by sorry

lemma IsNeighbourVector.residue_eq_of_smul_mem (hx : IsNeighbourVector w x) {a a' : LocInt w}
    (h_mem : (-singleAdele w (a : LocField w) + singleAdele w (a' : LocField w)) • x ∈
      stdLattice E n) : residue (LocInt w) a = residue (LocInt w) a' := by sorry

lemma IsNeighbourVector.exists_mul_add_eq_one (hx : IsNeighbourVector w x) {k : n}
    (hk : v (x k w) = exp 1) {t t' : 𝔸f E} (ht : t ∈ Ô E) (ht' : t' ∈ Ô E)
    (h_inv : ∀ u : FinPlace E, u ≠ w → t' u * t u = 1) :
    ∃ c ∈ Ô E, c * (x k + t) = 1 ∧ c • x ∈ stdLattice E n := by sorry

end NeighbourVector

section Reflection

section

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

lemma exists_quasiReflection {S : Set (FinPlace E)} {u : n → 𝔸f E} {c : 𝔸f E}
    (h_supp : ∀ a : FinPlace E, a ∉ S → star a ∉ S → ∀ i : n, u i a = 0)
    (h_trace : c + star c = star c * c * (star u ⬝ᵥ u)) :
    ∃ ρ ∈ Gf.supportedOn n S,
      ∀ z : n → 𝔸f E, (ρ : Matrix n n (𝔸f E)) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by sorry

end

variable {E n : Type*} [Field E] [CMType E] {w : FinPlace E} [Fintype n] {x b : n → 𝔸f E}
  [DecidableEq n] {ρ γ : Gf E n}

lemma exists_add_star_eq [WeilData E] {N : 𝔸f E} (hN : N ∈ Ô E) (h_star : star N = N)
    (h_supp : ∀ u : FinPlace E, u ≠ w → N u = 0) :
    ∃ t ∈ Ô E, t + star t = N ∧ ∃ t' ∈ Ô E, ∀ u : FinPlace E, u ≠ w → t' u * t u = 1 := by sorry

lemma IsNeighbourVector.exists_mapsNeighbour [WeilData E] (hx : IsNeighbourVector w x) :
    ∃ ρ ∈ Gf.supportedOn n {w}, MapsNeighbour ρ x := by sorry

lemma MapsNeighbour.of_smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1)
    (hρ : MapsNeighbour ρ (singleAdele w c • x)) : MapsNeighbour ρ x := by sorry

omit [DecidableEq n] in

lemma IsNeighbourVector.polarResidue_dot_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_sub : x - b ∈ stdLattice E n) :
    polarResidue ((star b ⬝ᵥ (x - b)) w) ∈ neighbourResidues w := by sorry

lemma MapsNeighbour.of_polarResidue_eq {x₁ x₂ : n → 𝔸f E} (hb : IsNeighbourVector w b)
    (hx₁ : IsNeighbourVector w x₁) (hx₂ : IsNeighbourVector w x₂)
    (h_sub₁ : x₁ - b ∈ stdLattice E n) (h_sub₂ : x₂ - b ∈ stdLattice E n)
    (h_res : polarResidue ((star b ⬝ᵥ (x₂ - b)) w) = polarResidue ((star b ⬝ᵥ (x₁ - b)) w))
    (hρ : MapsNeighbour ρ x₁) : MapsNeighbour ρ x₂ := by sorry

theorem exists_family_mapsNeighbour [WeilData E] (w : FinPlace E) :
    ∃ ρ : Projectivization (ResField w) (n → ResField w) × neighbourResidues w → Gf E n,
      (∀ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
        ρ p ∈ Gf.supportedOn n {w}) ∧
      ∀ x : n → 𝔸f E, IsNeighbourVector w x →
        ∃ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
          MapsNeighbour (ρ p) x := by sorry

theorem exists_isNeighbourVector_mulVec (hγ : γ ∉ stdLevel E n) :
    ∃ w : FinPlace E, γ.atPlace w ≠ 1 ∧
      ∃ z ∈ stdLattice E n, IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z) := by sorry

theorem q_mul_norm_finMultiplier_mul_sq_le [WeilData E] {z : n → 𝔸f E} (hz : z ∈ stdLattice E n)
    (h_vec : IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z))
    (hρ : MapsNeighbour ρ ((γ : Matrix n n (𝔸f E)) *ᵥ z)) :
    w.q * ‖finMultiplier (ρ * γ)‖ ^ 2 ≤ ‖finMultiplier γ‖ ^ 2 := by sorry

end Reflection

end New.SiegelWeil
