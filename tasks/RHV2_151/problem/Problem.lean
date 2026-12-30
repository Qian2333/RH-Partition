import Lib.DiscreteSeries.Theta.FockDualPair

noncomputable section

namespace New

open Fintype Finset

def doubledBlock (d : ℕ) : Finset ℤ :=
  (range d).image fun b : ℕ ↦ (d : ℤ) - 1 - 2 * b

def centredBlock (e : ℤ) (d : ℕ) : Finset ℤ :=
  (doubledBlock d).image fun x : ℤ ↦ 2 * e + x

def shiftedEntry {ι : Type} (γ : ℤ) (m : ℕ) (l : ι → ℤ) (i : ι) : ℤ :=
  l i - 2 * γ + m

structure IsBlockRule {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
    (γ γ' : ℤ) (l : HCParam s) (l' : HCParam t) : Prop where

  hasGap_left : l.HasGap (500 * (card n + card n') ^ 3)

  hasGap_right : l'.HasGap (500 * (card n + card n') ^ 3)

  entries_of_le : card n ≤ card n' →
    univ.image (shiftedEntry γ (card n) l') =
      univ.image (shiftedEntry γ' (card n') l) ∪ doubledBlock (card n' - card n)

  entries_of_ge : card n' ≤ card n →
    univ.image (shiftedEntry γ' (card n') l) =
      univ.image (shiftedEntry γ (card n) l') ∪ doubledBlock (card n - card n')

  sign_of_pos : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    0 < shiftedEntry γ' (card n') l c → s c = t r

  sign_of_neg : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    shiftedEntry γ' (card n') l c < 0 → s c = -t r

lemma mem_doubledBlock {d : ℕ} {x : ℤ} :
    x ∈ doubledBlock d ↔ |x| < d ∧ Even (x + d - 1) := by sorry

lemma mem_centredBlock {e y : ℤ} {d : ℕ} :
    y ∈ centredBlock e d ↔ ∃ b : ℕ, b < d ∧ y = 2 * e + d - 1 - 2 * b := by sorry

lemma card_doubledBlock (d : ℕ) : (doubledBlock d).card = d := by sorry

lemma card_centredBlock (e : ℤ) (d : ℕ) : (centredBlock e d).card = d := by sorry

lemma image_neg_centredBlock (e : ℤ) (d : ℕ) :
    (centredBlock e d).image Neg.neg = centredBlock (-e) d := by sorry

lemma lt_sign_mul_iff {d : ℕ} {u v : ℤˣ} {y : ℤ} :
    (d : ℤ) < (u * v : ℤˣ) * y ↔
      (d : ℤ) < |y| ∧ (0 < y → v = u) ∧ (y < 0 → v = -u) := by sorry

lemma exists_matched_of_entries_eq {C R : Type} [Fintype C] [Fintype R] {s : C → ℤˣ}
    {t : R → ℤˣ} {a : C → ℤ} {b : R → ℤ} {d : ℕ} (hcard : card R = card C + d)
    (ha : a.Injective) (hb : b.Injective) (hparity : ∀ r : R, Even (b r + d - 1))
    (hentries : univ.image b = univ.image a ∪ doubledBlock d)
    (hpos : ∀ (c : C) (r : R), a c = b r → 0 < a c → s c = t r)
    (hneg : ∀ (c : C) (r : R), a c = b r → a c < 0 → s c = -t r) :
    (∀ r : R, (∃ c : C, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r) ∨ |b r| < d) ∧
      ∀ c : C, ∃ r : R, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r := by sorry

lemma entries_eq_of_exists_matched {C R : Type} [Fintype C] [Fintype R] {s : C → ℤˣ}
    {t : R → ℤˣ} {a : C → ℤ} {b : R → ℤ} {d : ℕ} (hcard : card R = card C + d)
    (hb : b.Injective) (hparity : ∀ r : R, Even (b r + d - 1))
    (hrows : ∀ r : R, (∃ c : C, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r) ∨ |b r| < d)
    (hcols : ∀ c : C, ∃ r : R, b r = a c ∧ (d : ℤ) < (t r * s c : ℤˣ) * b r) :
    univ.image b = univ.image a ∪ doubledBlock d ∧
      (∀ (c : C) (r : R), a c = b r → 0 < a c → s c = t r) ∧
      ∀ (c : C) (r : R), a c = b r → a c < 0 → s c = -t r := by sorry

section BlockRule
variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

lemma shiftedEntry_injective {g : ℕ} (hl : l.HasGap g) (m : ℕ) :
    (shiftedEntry γ' m l).Injective := by sorry

lemma even_shiftedEntry_add_sub_one {g : ℕ} (hl : l.HasGap g) {m d : ℕ} (hd : card n = m + d)
    (c : n) : Even (shiftedEntry γ' m l c + d - 1) := by sorry

omit [Fintype n] in

lemma centredParam_swap_std (c : n) :
    (FockDualPair.std t s γ (-γ')).swap.centredParam (-l) c =
      -shiftedEntry γ' (card n') l c := by sorry

lemma isMatchedPair_std_iff (r : n') (c : n) :
    IsMatchedPair (.std t s γ (-γ')) l' (-l) r c ↔
      shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
        |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by sorry

lemma isMatch_std_iff :
    IsMatch (.std t s γ (-γ')) l' (-l) ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      (∀ r : n', (∃ c : n, shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ (card n) l' r| < (card n' : ℤ) - card n) ∧
      ∀ c : n, (∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ' (card n') l c| < (card n : ℤ) - card n' := by sorry

lemma IsMatch.std_symm (h : IsMatch (.std t s γ (-γ')) l' (-l)) :
    IsMatch (.std s t γ' (-γ)) l (-l') := by sorry

theorem IsBlockRule.symm (h : IsBlockRule γ γ' l l') : IsBlockRule γ' γ l' l := by sorry

lemma IsMatch.exists_row_of_le (h : IsMatch (.std t s γ (-γ')) l' (-l)) (hle : card n ≤ card n')
    (c : n) :
    ∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
      |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by sorry

lemma isBlockRule_iff_isMatch_of_le (hle : card n ≤ card n') :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by sorry

theorem isBlockRule_iff_isMatch :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by sorry

theorem IsBlockRule.neg (h : IsBlockRule γ γ' l l') :
    IsBlockRule (card n - γ) (card n' - γ') (toHCParam (-s) (-l)) (toHCParam t (-l')) := by sorry

theorem IsBlockRule.neg_signs (h : IsBlockRule γ γ' l l') :
    IsBlockRule γ γ' (toHCParam (-s) l) (toHCParam (-t) l') := by sorry

theorem IsBlockRule.shift (h : IsBlockRule γ γ' l l') (u u' : ℤ) :
    IsBlockRule (γ + u) (γ' + u') (toHCParam s fun c : n ↦ l c + 2 * u')
      (toHCParam t fun r : n' ↦ l' r + 2 * u) := by sorry

lemma IsBlockRule.shiftedEntry_ne_zero (h : IsBlockRule γ γ' l l') (hle : card n ≤ card n')
    (c : n) : shiftedEntry γ' (card n') l c ≠ 0 := by sorry

theorem isBlockRule_iff_of_offsets {e p p' : ℤ} (hle : card n ≤ card n')
    (hp : (card n : ℤ) - 2 * γ = p - 2 * e) (hp' : (card n' : ℤ) - 2 * γ' = p' - 2 * e) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + p) =
        univ.image (fun c : n ↦ l c + p') ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + p' = l' r + p → (s c ≠ t r ↔ l c + p' < 2 * e) := by sorry

theorem isBlockRule_iff_of_character {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + (card n : ℤ) / 2) (hγ' : γ' = e + (card n' : ℤ) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c + (card n' : ℤ) % 2) ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + (card n' : ℤ) % 2 = l' r + (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c + (card n' : ℤ) % 2 < 2 * e) := by sorry

theorem isBlockRule_iff_of_character_conj {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + ((card n : ℤ) + 1) / 2) (hγ' : γ' = e + ((card n' : ℤ) + 1) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r - (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c - (card n' : ℤ) % 2) ∪
          centredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c - (card n' : ℤ) % 2 = l' r - (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c - (card n' : ℤ) % 2 < 2 * e) := by sorry

end BlockRule

end New

end
