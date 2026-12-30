import Lib.Cohomology.Hodge.CupProduct

noncomputable section

namespace New.Variety

open CategoryTheory Function DirectSum TotalH Finsupp H

variable {A C : Type 1} [Category A] [Category C]
  {Φ : (A ⥤ Ab) ⥤ AbFunctor C} [@IsExactFunctor A C _ _ Φ] {G : A ⥤ Ab} {S S' : AbFunctor A}
  {n e : ℕ} {F N M : AbFunctor C} {I : Type _} [DecidableEq I] {d : I → ℕ}
  (θ : ∀ i : I, H (Φ G) F (d i)) {X : ShortComplex (AbFunctor A)} (h : X.ShortExact)

def lerayHirsch (S : AbFunctor A) : (I →₀ TotalH S G) →ₗ[ℤ] TotalH (Φ S) F :=
  lsum ℤ fun i ↦ (mapThenComp Φ (θ i).toTotalH).toIntLinearMap

abbrev IsLerayHirschBasis (S : AbFunctor A) : Prop := Bijective (lerayHirsch θ S)

section

omit [DecidableEq I]

lemma lerayHirsch_single (i : I) (x : TotalH S G) :
    lerayHirsch θ S (.single i x) = .comp (.map Φ x) (θ i).toTotalH := by sorry

lemma lerayHirsch_naturality {A' C' : Type 1} [Category A'] [Category C']
    {Φ' : (A' ⥤ Ab) ⥤ AbFunctor C'} [@IsExactFunctor A' C' _ _ Φ'] {G' T : AbFunctor A'}
    {F' : AbFunctor C'} {θ' : (i : I) → H (Φ'.obj G') F' (d i)} (r : TotalH S G →+ TotalH T G')
    {r' : TotalH (Φ.obj S) F →+ TotalH (Φ'.obj T) F'} (h_intertwine : ∀ (i : I) (x : TotalH S G),
      mapThenComp Φ' (of (H (Φ'.obj G') F') (d i) (θ' i)) (r x) =
        r' (mapThenComp Φ (θ i).toTotalH x))
    (w : I →₀ TotalH S G) :
    lerayHirsch θ' T (w.mapRange r r.map_zero) = r' (lerayHirsch θ S w) := by sorry

lemma lerayHirsch_mapRange_comp {ξ : TotalH S' S} {ζ : TotalH (Φ.obj S') (Φ.obj S)}
    (hξ : TotalH.map Φ ξ = ζ) (w : I →₀ TotalH S G) :
    lerayHirsch θ S' (w.mapRange (TotalH.comp ξ) (TotalH.comp ξ).map_zero) =
      .comp ζ (lerayHirsch θ S w) := by sorry

end

open scoped Classical in

@[aesop simp]
def degreeTrunc (d : I → ℕ) (n : ℕ) :=
  (finsuppLequivDFinsupp (M := TotalH S G) ℤ).symm.conj
    (DFinsupp.mapRange.linearMap fun i ↦ lmap fun m ↦ if m + d i < n then .id else 0)

lemma degreeTrunc_comp_precomp (ξ : H (C := C) M N e) :
    have φ := mapRange.linearMap (TotalH.comp (F := F) ξ.toTotalH).toIntLinearMap
    φ ∘ₗ degreeTrunc d n = degreeTrunc d (n + e) ∘ₗ φ := by sorry

lemma degreeTrunc_comp_lerayHirsch (S : AbFunctor A) (n : ℕ) :
    have φ := lsingle () ∘ₗ lerayHirsch θ S
    φ ∘ₗ degreeTrunc d n = degreeTrunc 0 n ∘ₗ φ := by sorry

def truncMap {J b m φ} [DecidableEq J]
    (h : φ ∘ₗ degreeTrunc (A := A) (G := G) (S := S) (I := I) d n =
      degreeTrunc (A := C) (G := F) (S := N) (I := J) b m ∘ₗ φ) :
    (.of (degreeTrunc (A := A) (G := G) (S := S) (I := I) d n).range : Ab) →+
      (.of (degreeTrunc (A := C) (G := F) (S := N) (I := J) b m).range : Ab) :=

  show (.of (degreeTrunc d n).range : Ab) →+ (.of (degreeTrunc b m).range : Ab) from
    (φ.restrict (by
      rintro _ ⟨w, rfl⟩
      exact ⟨φ w, congr($h w).symm⟩)).toAddMonoidHom

variable {θ}

lemma isLerayHirschBasis_iff_allBijective_truncMap : IsLerayHirschBasis θ S ↔
    AllBijective fun n : ℕ ↦ truncMap (degreeTrunc_comp_lerayHirsch θ S n) := by sorry

lemma truncMap.exact_of_exact {S : AbFunctor C} {n e : ℕ} {F N M : AbFunctor C} {I : Type _}
    [DecidableEq I] {d : I → ℕ} {ξ : H M N e} {ζ : H S M n}
    (h_exact : Exact (TotalH.comp (F := F) (of (H M N) e ξ))
      (TotalH.comp (C := C) (of (H S M) n ζ))) (m : ℕ) :
    Exact (truncMap (degreeTrunc_comp_precomp (n := m) (F := F) (d := d) ξ))
      (truncMap (degreeTrunc_comp_precomp ζ)) := by sorry

def truncMap.longExact : LongExactSeq where

  A n := .of (degreeTrunc (S := X.X₃) (G := G) d n).range
  B n := .of (degreeTrunc (S := X.X₂) (G := G) d (n + 0)).range
  C n := .of (degreeTrunc (S := X.X₁) (G := G) d (n + 0 + 0)).range
  f _ := truncMap (degreeTrunc_comp_precomp (.mk₀ X.g))
  g _ := truncMap (degreeTrunc_comp_precomp (.mk₀ X.f))
  δ _ := truncMap (degreeTrunc_comp_precomp h.extClass)

  injective_f := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ -
    ext
    simp [degreeTrunc]
  exact_f_g := exact_of_exact (exact_triangle h G).1
  exact_g_delta := exact_of_exact (exact_triangle h G).2.1
  exact_delta_f := exact_of_exact (exact_triangle h G).2.2

lemma lerayHirsch.longExact_hom :
    have t {S : AbFunctor A} (n : ℕ) := truncMap (degreeTrunc_comp_lerayHirsch θ S n)
    (truncMap.longExact h).Hom (truncMap.longExact (h.map_of_exact Φ)) t t t := by sorry

lemma lerayHirsch.devissage :
    Devissage fun (S : A ⥤ Ab) (n : ℕ) ↦ truncMap (degreeTrunc_comp_lerayHirsch θ S n) := by sorry

lemma isClosedClass_isLerayHirschBasis : IsClosedClass fun S : A ⥤ Ab ↦ IsLerayHirschBasis θ S := by sorry

lemma Devissage.allBijective_of_allBijective_sigma_reprBy {A B : C ⥤ Ab → ℕ → Type _}
    {f : (N : C ⥤ Ab) → (n : ℕ) → A N n → B N n} (hf : Devissage (D := C) (A := A) (B := B) f)
    (h_sum : ∀ (ι : Type 1) (c : ι → C),
      AllBijective (f (freeAb.obj (sigma fun i : ι ↦ reprBy (c i))))) (S : C ⥤ Ab) :
    AllBijective (f S) := by sorry

lemma isLerayHirschBasis_of_reprBy [Finite I] {φ : C ⥤ A}
    {θ : ∀ i : I, H (restrictAlong φ G) F (d i)}
    (h_repr : ∀ c : A, IsLerayHirschBasis θ (freeAb (reprBy c))) (S : AbFunctor A) :
    IsLerayHirschBasis θ S := by sorry

end New.Variety

end
