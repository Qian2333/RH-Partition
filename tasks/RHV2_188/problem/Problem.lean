import Lib.DiscreteSeries.Theta.BlockRule

namespace New

open Fintype Finset

structure CentreSystem (ι : Type) where

  centres : Finset ι

  centre : ι → ℤ

  length : ι → ℕ

  isUp : ι → Bool

  stem : Finset ℤ

namespace CentreSystem

section Definitions

variable {ι : Type} [DecidableEq ι] (X : CentreSystem ι)

def block (c : ι) : Finset ℤ := centredBlock (X.centre c) (X.length c)

def entries (B : Finset ι) : Finset ℤ := X.stem ∪ B.biUnion X.block

def rank (B : Finset ι) : ℕ := #X.stem + ∑ c ∈ B, X.length c

def lowering (B : Finset ι) : ℤ := if Odd #X.stem ∧ Odd #B then 1 else 0

def CountsFor (c : ι) (y : ℤ) : Prop :=
  if X.isUp c then 2 * X.centre c < y else y < 2 * X.centre c

instance (c : ι) (y : ℤ) : Decidable (X.CountsFor c y) := by
  unfold CountsFor
  infer_instance

def sign (B : Finset ι) (y : ℤ) : ℤˣ := (-1) ^ #{c ∈ X.centres \ B | X.CountsFor c y}

structure IsSeparated (h : ℕ) : Prop where

  length_mod_two : ∀ c ∈ X.centres, X.length c % 2 = #X.stem % 2

  odd_add_card : ∀ y ∈ X.stem, Odd (y + #X.stem)

  stem_far : ∀ c ∈ X.centres, ∀ y ∈ X.stem, (h + X.length c : ℤ) ≤ |y - 2 * X.centre c|

  block_far : ∀ c ∈ X.centres, ∀ c' ∈ X.centres, c' ≠ c →
    ∀ y ∈ X.block c', (h + X.length c : ℤ) ≤ |y - 2 * X.centre c|

structure IsParam (B : Finset ι) (σ : ℤˣ) {n : Type} [Fintype n] {s : n → ℤˣ} (l : HCParam s) :
    Prop where

  card_eq : card n = X.rank B

  image_eq : univ.image (fun x : n ↦ l x + X.lowering B) = X.entries B

  sign_eq : ∀ x : n, s x = σ * X.sign B (l x + X.lowering B)

end Definitions

lemma IsSeparated.subset {ι : Type} {X : CentreSystem ι} {h : ℕ} (hX : X.IsSeparated h)
    {C : Finset ι} (hC : C ⊆ X.centres) : IsSeparated { X with centres := C } h := by sorry

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

lemma entries_insert : X.entries (insert c B) = X.entries B ∪ X.block c := by sorry

lemma rank_insert (hcB : c ∉ B) : X.rank (insert c B) = X.rank B + X.length c := by sorry

lemma sign_eq_ite_sign_insert (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.sign B y = if X.CountsFor c y then -X.sign (insert c B) y else X.sign (insert c B) y := by sorry

omit [DecidableEq ι] in

lemma IsSeparated.add_length_le_abs_sub_two_mul_centre (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) (hy : y ∈ X.entries B) :
    (h + X.length c : ℤ) ≤ |y - 2 * X.centre c| := by sorry

omit [DecidableEq ι] in

lemma IsSeparated.disjoint_entries_block (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) : Disjoint (X.entries B) (X.block c) := by sorry

lemma IsSeparated.card_entries (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    #(X.entries B) = X.rank B := by sorry

omit [DecidableEq ι] in

lemma IsSeparated.odd_add_card_of_mem_entries (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hy : y ∈ X.entries B) : Odd (y + #X.stem) := by sorry

lemma IsSeparated.rank_mod_two (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    (X.rank B : ℤ) % 2 = #X.stem % 2 - X.lowering B := by sorry

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

lemma IsParam.add_lowering_mem (hl : X.IsParam B σ l) (x : n) :
    l x + X.lowering B ∈ X.entries B := by sorry

lemma IsParam.neg_signs (hl : X.IsParam B σ l) : X.IsParam B (-σ) (toHCParam (-s) l) := by sorry

lemma IsParam.exists_not_countsFor_iff_of_sign_ne (hl : X.IsParam B σ l) {x x' : n}
    (h_sign_ne : s x ≠ s x') :
    ∃ c ∈ X.centres \ B,
      ¬(X.CountsFor c (l x + X.lowering B) ↔ X.CountsFor c (l x' + X.lowering B)) := by sorry

theorem IsParam.hasGap (hl : X.IsParam B σ l) (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    l.HasGap h := by sorry

lemma IsSeparated.lowering_eq_rank_emod_two (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.lowering B = (X.rank (insert c B) : ℤ) % 2 ∧
      X.lowering (insert c B) = (X.rank B : ℤ) % 2 := by sorry

lemma IsParam.card_le_card_insert (hl : X.IsParam B σ l) (hl' : X.IsParam (insert c B) σ l')
    (hcB : c ∉ B) : card n ≤ card n' := by sorry

lemma IsParam.image_eq_union_and_sign_ne_iff (hl : X.IsParam B σ l)
    (hl' : X.IsParam (insert c B) σ l') (hX : X.IsSeparated h) (hB : B ⊆ X.centres)
    (hc : c ∈ X.centres) (hcB : c ∉ B) :
    univ.image (fun r : n' ↦ l' r + (card n : ℤ) % 2) =
        univ.image (fun x : n ↦ l x + (card n' : ℤ) % 2) ∪
          centredBlock (X.centre c) (card n' - card n) ∧
      ∀ (x : n) (r : n'), l x + (card n' : ℤ) % 2 = l' r + (card n : ℤ) % 2 →
        (s x ≠ t r ↔ X.CountsFor c (l x + (card n' : ℤ) % 2)) := by sorry

theorem IsParam.isBlockRule_insert_of_down {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_down : X.isUp c = false) :
    IsBlockRule (X.centre c + (card n : ℤ) / 2) (X.centre c + (card n' : ℤ) / 2) l l' := by sorry

theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.centre c + ((card n : ℤ) + 1) / 2) (-X.centre c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by sorry

end CentreSystem

end New
