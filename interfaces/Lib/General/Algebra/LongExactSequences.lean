import Lib.Cohomology.Etale.Basic

section LongExactSeq

open Function

namespace New.Variety

structure LongExactSeq.{u} where

  {A B C : ℕ → Ab.{u}}

  f (n : ℕ) : A n →+ B n

  g (n : ℕ) : B n →+ C n

  δ (n : ℕ) : C n →+ A (n + 1)

  injective_f : Injective (f 0)

  exact_f_g (n : ℕ) : Exact (f n) (g n)

  exact_g_delta (n : ℕ) : Exact (g n) (δ n)

  exact_delta_f (n : ℕ) : Exact (δ n) (f (n + 1))

structure LongExactSeq.Hom (L L' : LongExactSeq) (a : ∀ n : ℕ, L.A n →+ L'.A n)
    (b : ∀ n : ℕ, L.B n →+ L'.B n) (c : ∀ n : ℕ, L.C n →+ L'.C n) where

  comm_f (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)

  comm_g (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)

  comm_delta (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

abbrev LongExactSeq.rotate (L : LongExactSeq) : LongExactSeq where
  A
    | 0 => AddCommGrpCat.of PUnit
    | n + 1 => L.C n
  B := L.A
  C := L.B
  f
    | 0 => 0
    | n + 1 => L.δ n
  g := L.f
  δ := L.g
  injective_f := fun x y _ ↦ (rfl : x = y)
  exact_f_g

    | 0 => by simp [Exact, ← L.injective_f.eq_iff, eq_comm]
    | n + 1 => L.exact_delta_f n
  exact_g_delta := L.exact_f_g
  exact_delta_f := L.exact_g_delta

def LongExactSeq.rotateMap {L L' : LongExactSeq} (c : (n : ℕ) → L.C n →+ L'.C n) :
    (n : ℕ) → L.rotate.A n →+ L'.rotate.A n
  | 0 => 0
  | n + 1 => c n

lemma LongExactSeq.Hom.rotate {L L' : LongExactSeq} {a : (n : ℕ) → L.A n →+ L'.A n}
    {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n} (h : Hom L L' a b c) :
    L.rotate.Hom L'.rotate (rotateMap c) a b := by sorry

end New.Variety

end LongExactSeq

namespace New.Variety

open CategoryTheory Abelian.Ext Function LongExactSeq H ShortComplex

variable {A B A' B' : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) {r : ℕ}
  {C C' : Type 1} [Category C] [Category C']
  {F N : AbFunctor C} {F' : AbFunctor C'} {n : ℕ} {N' : AbFunctor C'} {L : LongExactSeq}
  {L' : LongExactSeq} {S : ShortComplex (AbFunctor C)} {S' : ShortComplex (AbFunctor C')}
  {a : (n : ℕ) → L.A n →+ L'.A n} {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n}

def BijectiveUpTo (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Function.Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

variable {f}

lemma BijectiveUpTo.injective (h : BijectiveUpTo f r) (hn : 2 * n < r) : Function.Injective (f n) := by sorry

lemma BijectiveUpTo.surjective (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) := by sorry

lemma allBijective_iff_forall_bijectiveUpTo : AllBijective f ↔ ∀ r : ℕ, BijectiveUpTo f r := by sorry

lemma BijectiveUpTo.congr {g : ∀ n : ℕ, A' n → B' n} {a : (i : ℕ) → A i → A' i}
    {b : (i : ℕ) → B i → B' i} (ha : AllBijective a) (hb : AllBijective b)
    (h_sq : ∀ (n : ℕ) (x : A n), b n (f n x) = g n (a n x)) :
    BijectiveUpTo f r ↔ BijectiveUpTo g r := by sorry

lemma Comparison.bijective_iff_of_comm_sq {A B A' B' : Sort*} {f : A → B} {f' : A' → B'}
    {g : A → A'} {g' : B → B'} (h_comm : ∀ x : A, f' (g x) = g' (f x)) (hg : Bijective g)
    (hg' : Bijective g') : Bijective f ↔ Bijective f' := by sorry

namespace LongExactSeq

lemma exact_of_shortComplex_exact {S : ShortComplex Ab} (hS : S.Exact) : Function.Exact S.f S.g := by sorry

noncomputable def contravariant (hS : S.ShortExact) (F : AbFunctor C) : LongExactSeq :=

  { mk _ _ _ (injective_f := precomp_mk₀_injective_of_epi F (hg := hS.epi_g))
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₂' hS F n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₁' hS F n (n + 1) (by lia)))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₃' ..)) with
    f := H.map F S.g
    g := H.map F S.f }

noncomputable def covariant (hS : S.ShortExact) (N : AbFunctor C) : LongExactSeq :=

  mk _ _ _ (injective_f := postcomp_mk₀_injective_of_mono N (hf := hS.mono_f))
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₂' N hS n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₃' N hS n (n + 1) rfl))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (covariant_sequence_exact₁' ..))

namespace Hom

lemma bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq}
    {a : (i : ι) → (n : ℕ) → L.A n →+ (L' i).A n} {b : (i : ι) → (n : ℕ) → L.B n →+ (L' i).B n}
    {c : (i : ι) → (n : ℕ) → L.C n →+ (L' i).C n} (hom : ∀ i : ι, Hom L (L' i) (a i) (b i) (c i))
    (hb : Bijective (swap fun (i : ι) (x : L.B n) ↦ b i n x))
    (hc : Bijective (swap fun (i : ι) (x : L.C n) ↦ c i n x)) (hδ : Surjective (L.δ n))
    (hδ' : ∀ i : ι, Surjective ((L' i).δ n)) :
    Bijective (swap fun (i : ι) (x : L.A n.succ) ↦ a i n.succ x) := by sorry

lemma eq_zero_of_delta_eq_zero (h : LongExactSeq.Hom L L' a b c) (ha : Surjective (a n))
    (hb : Function.Injective (b n)) (x : L.C n) (hc : c n x = 0) (hδ : L.δ n x = 0) : x = 0 := by sorry

lemma exists_preimage_mod_f (h : LongExactSeq.Hom L L' a b c)
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, (∃ w : L'.A n, y = b n z + L'.f n w) ∧ L.g n z = x := by sorry

lemma exists_preimage (h : Hom L L' a b c) (ha : Surjective (a n))
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, b n z = y ∧ L.g n z = x := by sorry

lemma rotateMap_injective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Function.Injective (c m)) : Function.Injective (rotateMap c n) := by sorry

lemma rotateMap_surjective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Surjective (c m)) : Surjective (rotateMap c n) := by sorry

lemma four_lemma (h : Hom L L' a b c) (hb : BijectiveUpTo (fun n : ℕ ↦ b n) r)
    (hc : BijectiveUpTo (fun n : ℕ ↦ c n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ a n) r := by sorry

lemma five_lemma (h : Hom L L' a b c) (hc : AllBijective fun n : ℕ ↦ c n) :
    (AllBijective fun n : ℕ ↦ b n) ↔ AllBijective fun n : ℕ ↦ a n := by sorry

end Hom

end LongExactSeq

set_option backward.isDefEq.respectTransparency false

lemma LongExactSeq.f_injective_of_g_surjective (L : LongExactSeq)
    (hg : ∀ m : ℕ, m < n → Surjective (L.g m)) : Function.Injective (L.f n) := by sorry

lemma Comparison.pull_apply {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F')
    (α : N' ⟶ c.functor ⋙ N) (x : H N F n) :
    c.pull α n x = (mk₀ α).comp
      ((x.mapExactFunctor (restrictAlong c.functor)).comp (mk₀ c.coeffHom) (add_zero n))
        (zero_add n) := by sorry

lemma Comparison.pull_hom_contravariant (hS : S.ShortExact) (hS' : S'.ShortExact)
    (c : Comparison F F') (τ : S' ⟶ S.map (restrictAlong c.functor)) :
    (contravariant hS F).Hom (contravariant hS' F') (c.pull τ.τ₃) (c.pull τ.τ₂) (c.pull τ.τ₁) := by sorry

lemma Comparison.pull_hom_covariant (hS : S.ShortExact) (hS' : S'.ShortExact) {φ : C' ⥤ C}
    (τ : S.map (restrictAlong φ) ⟶ S') (α : N' ⟶ φ ⋙ N) :
    LongExactSeq.Hom (LongExactSeq.covariant hS N) (LongExactSeq.covariant hS' N')
      (pull ⟨φ, τ.τ₁⟩ α) (pull ⟨φ, τ.τ₂⟩ α) (pull ⟨φ, τ.τ₃⟩ α) := by sorry

lemma isCohomEquiv_iff_subsingleton (hS : S.ShortExact) :
    IsCohomEquiv F S.f ↔ ∀ n : ℕ, Subsingleton (H S.X₃ F n) := by sorry

lemma isCohomEquiv_quotient_of_acyclic (hS : S.ShortExact)
    (hX₁ : ∀ (n : ℕ) (x : H S.X₁ F n), x = 0) : IsCohomEquiv F S.g := by sorry

end New.Variety

section DisjointUnions

open CategoryTheory Abelian.Ext Function New.Variety Comparison LongExactSeq ShortComplex

lemma New.Variety.H.sigma_bijective {C : Type 1} [Category C] {ι : Type 1} (X : ι → C ⥤ Type 1)
    (F : AbFunctor C) (n : ℕ) :
    Bijective fun (x : H (freeAb.obj (sigma X)) F n) (i : ι) ↦
      map F (freeAb.map (sigma.ι (C := C) (J := ι) X i)) n x := by sorry

end DisjointUnions

namespace New.Variety

open CategoryTheory Abelian.Ext Comparison piAbFunctor LongExactSeq Function AddCommGrpCat

variable {C : Type 1} [Category C]
  {N : AbFunctor C} {I : Type} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

def kerComplex : ShortComplex (AbFunctor C) where
  X₁ :=
    { obj A := AddCommGrpCat.of (β.app A).hom.ker
      map f := ofHom (((M.map f).hom.domRestrict _).codRestrict _ (by simp_all)) }
  X₂ := M
  X₃ := G
  f := { app _ := ofHom (AddSubgroup.subtype _) }
  g := β
  zero := by
    ext A ⟨x, hx⟩
    exact hx

lemma kerComplex_shortExact {α : M ⟶ G} (hα : ∀ c : C, Surjective (α c)) :
    (kerComplex α).ShortExact := by sorry

lemma exists_acyclic_cover (M : C ⥤ Ab) :
    ∃ (ι : Type 1) (c : ι → C) (g : freeAb (sigma fun i : ι ↦ reprBy (c i)) ⟶ M)
      (h_ses : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ), Surjective ((contravariant h_ses F).δ n) := by sorry

def piAbFunctor.lift (f : ∀ i : I, N ⟶ F i) : N ⟶ piAbFunctor F where
  app A := ofHom (AddMonoidHom.pi fun i ↦ ((f i).app A).hom)
  naturality A B φ := by
    ext x
    exact funext fun i ↦ (f i).naturality_apply φ x

lemma H.pi_bijective (n : ℕ) :
    Bijective fun (x : H N (piAbFunctor F) n) (i : I) ↦ push N (π F i) n x := by sorry

end New.Variety
