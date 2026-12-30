import Lib.Base

open Module LinearMap Polynomial InnerProductSpace

noncomputable section

namespace New

section GenEigenspace

variable {B B' : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
  {A T : End ℂ B} {A' T' : End ℂ B'}

abbrev restrictGenEigenspace (h : Commute A T) (μ : ℂ) : End ℂ (A.maxGenEigenspace μ) :=
  T.restrict fun _ hx ↦ End.mapsTo_maxGenEigenspace_of_comm h μ hx

lemma restrictGenEigenspace_pow (h : Commute A T) (μ : ℂ) (i : ℕ) :
    restrictGenEigenspace h μ ^ i = restrictGenEigenspace (h.pow_right i) μ := by sorry

variable [Module.Finite ℂ B] [Module.Finite ℂ B']

lemma trace_restrictGenEigenspace_mul (h : Commute A T) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ)
        (restrictGenEigenspace (T := A * T) ((Commute.refl A).mul_right h) μ) =
      μ * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by sorry

lemma trace_restrictGenEigenspace_pow_mul (h : Commute A T) (μ : ℂ) (l : ℕ) :
    trace ℂ (A.maxGenEigenspace μ)
        (restrictGenEigenspace (T := A ^ l * T) ((Commute.self_pow A l).mul_right h) μ) =
      μ ^ l * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by sorry

lemma trace_pow_mul_eq_sum (h : Commute A T) {S : Finset ℂ}
    (hS : ∀ μ : ℂ, μ ∉ S → A.maxGenEigenspace μ = ⊥) (l : ℕ) :
    trace ℂ B (A ^ l * T) =
      ∑ μ ∈ S, μ ^ l * trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) := by sorry

lemma eq_of_sum_pow_mul_eq {S : Finset ℂ} {a a' : ℂ → ℂ}
    (h_sum : ∀ l : ℕ, ∑ μ ∈ S, μ ^ l * a μ = ∑ μ ∈ S, μ ^ l * a' μ) {μ : ℂ} (hμ : μ ∈ S) :
    a μ = a' μ := by sorry

lemma exists_finset_maxGenEigenspace_eq_bot (A : End ℂ B) (A' : End ℂ B') (μ : ℂ) :
    ∃ S : Finset ℂ, μ ∈ S ∧
      (∀ ν : ℂ, ν ∉ S → A.maxGenEigenspace ν = ⊥) ∧
      ∀ ν : ℂ, ν ∉ S → A'.maxGenEigenspace ν = ⊥ := by sorry

lemma trace_restrictGenEigenspace_eq (h : Commute A T) (h' : Commute A' T')
    (h_trace : ∀ l : ℕ, trace ℂ B (A ^ l * T) = trace ℂ B' (A' ^ l * T')) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) =
      trace ℂ (A'.maxGenEigenspace μ) (restrictGenEigenspace h' μ) := by sorry

lemma trace_restrictGenEigenspace_eq_of_ne_zero (h : Commute A T) (h' : Commute A' T')
    (h_trace : ∀ l : ℕ, trace ℂ B (A ^ (l + 1) * T) = trace ℂ B' (A' ^ (l + 1) * T'))
    {μ : ℂ} (hμ : μ ≠ 0) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace h μ) =
      trace ℂ (A'.maxGenEigenspace μ) (restrictGenEigenspace h' μ) := by sorry

lemma trace_restrictGenEigenspace_one (A : End ℂ B) (μ : ℂ) :
    trace ℂ (A.maxGenEigenspace μ) (restrictGenEigenspace (Commute.one_right A) μ) =
      finrank ℂ (A.maxGenEigenspace μ) := by sorry

lemma charpoly_eq_of_finrank_maxGenEigenspace_eq
    (h_finrank : ∀ μ : ℂ, finrank ℂ (A.maxGenEigenspace μ) = finrank ℂ (A'.maxGenEigenspace μ)) :
    A.charpoly = A'.charpoly := by sorry

lemma charpoly_eq_of_trace_pow_eq (h_trace : ∀ l : ℕ, trace ℂ B (A ^ l) = trace ℂ B' (A' ^ l)) :
    A.charpoly = A'.charpoly := by sorry

lemma finrank_maxGenEigenspace_zero_of_det_ne_zero (h_det : T.det ≠ 0) :
    finrank ℂ (T.maxGenEigenspace 0) = 0 := by sorry

lemma charpoly_eq_of_trace_pow_succ_eq (h_det : T.det ≠ 0) (h_det' : T'.det ≠ 0)
    (h_trace : ∀ i : ℕ, trace ℂ B (T ^ (i + 1)) = trace ℂ B' (T' ^ (i + 1))) :
    T.charpoly = T'.charpoly := by sorry

lemma det_one_add_smul_of_isIdempotentElem {e : End ℂ B} (he : IsIdempotentElem e) (c : ℂ) :
    (1 + c • e).det = (1 + c) ^ finrank ℂ (range e) := by sorry

end GenEigenspace

variable {B B' : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
variable {d c : ℝ}

structure LineRelation (d c : ℝ) (A Tp Tm e : End ℂ B) : Prop where

  d_pos : 0 < d

  c_pos : 0 < c

  idem : IsIdempotentElem e

  adjoint : ∀ x y : B, ⟪Tp x, y⟫_ℂ = ⟪x, Tm y⟫_ℂ

  mul_eq : Tp * Tm = (d : ℂ) • (1 + (c : ℂ) • e)

  commute_plus : Commute A Tp

  commute_minus : Commute A Tm

namespace LineRelation

variable {A Tp Tm e : End ℂ B} {A' Tp' Tm' e' : End ℂ B'}

lemma mean_eq (h : LineRelation d c A Tp Tm e) :
    e = (c : ℂ)⁻¹ • ((d : ℂ)⁻¹ • (Tp * Tm) - 1) := by sorry

lemma commute_mean (h : LineRelation d c A Tp Tm e) : Commute A e := by sorry

lemma mapsTo_mean (h : LineRelation d c A Tp Tm e) {H : Submodule ℂ B}
    (h_plus : ∀ x ∈ H, Tp x ∈ H) (h_minus : ∀ x ∈ H, Tm x ∈ H) : ∀ x ∈ H, e x ∈ H := by sorry

lemma restrict (h : LineRelation d c A Tp Tm e) {H : Submodule ℂ B} (hA : ∀ x ∈ H, A x ∈ H)
    (h_plus : ∀ x ∈ H, Tp x ∈ H) (h_minus : ∀ x ∈ H, Tm x ∈ H) :
    LineRelation d c (A.restrict hA) (Tp.restrict h_plus) (Tm.restrict h_minus)
      (e.restrict (h.mapsTo_mean h_plus h_minus)) := by sorry

lemma restrict_maxGenEigenspace (h : LineRelation d c A Tp Tm e) (α : ℂ) :
    LineRelation d c (restrictGenEigenspace (T := A) (.refl A) α)
      (restrictGenEigenspace (T := Tp) h.commute_plus α)
      (restrictGenEigenspace (T := Tm) h.commute_minus α)
      (restrictGenEigenspace (T := e) h.commute_mean α) := by sorry

variable [Module.Finite ℂ B] [Module.Finite ℂ B']

lemma norm_det_sq (h : LineRelation d c A Tp Tm e) :
    ‖Tp.det‖ ^ 2 = d ^ finrank ℂ B * (1 + c) ^ finrank ℂ (range e) := by sorry

lemma det_ne_zero (h : LineRelation d c A Tp Tm e) : Tp.det ≠ 0 := by sorry

lemma finrank_range_eq_of_charpoly_eq (h : LineRelation d c A Tp Tm e)
    (h' : LineRelation d c A' Tp' Tm' e') (h_charpoly : Tp.charpoly = Tp'.charpoly) :
    finrank ℂ (range e) = finrank ℂ (range e') := by sorry

lemma finrank_range_restrictGenEigenspace_eq (h : LineRelation d c A Tp Tm e)
    (h' : LineRelation d c A' Tp' Tm' e')
    (h_trace : ∀ l i : ℕ,
      trace ℂ B (A ^ (l + 1) * Tp ^ (i + 1)) = trace ℂ B' (A' ^ (l + 1) * Tp' ^ (i + 1)))
    {α : ℂ} (hα : α ≠ 0) :
    finrank ℂ (range (restrictGenEigenspace (T := e) h.commute_mean α)) =
      finrank ℂ (range (restrictGenEigenspace (T := e') h'.commute_mean α)) := by sorry

theorem trace_mul_mean_eq (h : LineRelation d c A Tp Tm e) (h' : LineRelation d c A' Tp' Tm' e')
    (h_trace : ∀ l i : ℕ,
      trace ℂ B (A ^ (l + 1) * Tp ^ (i + 1)) = trace ℂ B' (A' ^ (l + 1) * Tp' ^ (i + 1))) :
    trace ℂ B (A * e) = trace ℂ B' (A' * e') := by sorry

end LineRelation

end New

end
