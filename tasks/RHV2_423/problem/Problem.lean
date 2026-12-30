import Lib.General.Combinatorics
import Lib.Shimura.HeckeTower.Model
import Lib.Shimura.Transfer.MarkedPairs

namespace New.Variety

open NumberField Matrix CategoryTheory Polynomial LinearMap Finset Nat ModuliPoint QuotientAddGroup

variable {E : Type} [Field E] [CMBase E] {d₀ : ℕ}
  {n : Type} [Fintype n] [DecidableEq n] [HasQuadSubfield d₀ E]
  {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E} (X : Model n d₀ 𝔑 ν R)

def IsNullHecke (ν h : ℕ) (b : heckeAlgebra n ℂ 𝔑) : Prop :=
  IsRegularHecke b →
  ∀ α : Fin ν → 𝓞 E,
    (countTerm True b 1).support.Finite ∧
    ∑ᶠ x, countTerm True b (fun P μ ↦ (localTerm (2 * α) P μ).coeff h) x = 0

def OccursInWeight (a ν : ℕ) (θ : SafePlace 𝔑 → ℕ → ℂ) (h : ℕ) : Prop :=
  ∀ (s : Finset (List (SafePlace 𝔑 × ℕ))) (c : List (SafePlace 𝔑 × ℕ) → ℂ),
    ∑ L ∈ s, c L * (L.map ↿θ).prod = 1 →
    ¬∀ b : heckeAlgebra (Fin a) ℂ 𝔑, IsNullHecke ν h (b * ∑ L ∈ s, c L • (L.map tauHecke).prod)

private lemma realVecAction_eq_toLin' (B : Matrix n n E) :
    realVecAction B = Matrix.toLin' (B.map cmEmbedding) := by sorry

lemma relIndex_comap_one_sub_two_smul {x : GL n (𝔸f E)} {z B : Matrix n n E}
    (hz : ∀ i k : n, (x⁻¹.val * z.map (algebraMap E (𝔸f E)) * x.val :) i k ∈ Ô E) (β : 𝓞 E)
    (hB : B = 1 - ((2 * β : 𝓞 E) : E) • z) :
    frameLattice x ≤ (frameLattice x).comap (realVecAction B).toAddMonoidHom ∧
    B.det ≠ 0 ∧
    (frameLattice x).relIndex ((frameLattice x).comap (realVecAction B).toAddMonoidHom) =
      ∏ σ : E →+* ℂ, σ B.det := by sorry

noncomputable abbrev tripleClass (𝔑 : 𝓞 E) (x : GL n (𝔸f E)) (t : GL n E × n) :
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  ⟦((x : GL n (𝔸f E) ⧸ levelGU n 𝔑), t)⟧

lemma triple_class_eq_iff {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : p.reflection = eigenReflection True t.fst t.snd)
    (ht' : p'.reflection = eigenReflection True t'.fst t'.snd) :
    tripleClass 𝔑 p.frame t = tripleClass 𝔑 p'.frame t' ↔
      ∃ w : GL n E,
        (w * t'.fst * w⁻¹, t'.snd) = t ∧
        p'.IsLevelIso (levelGU n 𝔑) w {p with markedPoint j := realVecAction w (p'.markedPoint
          j)} := by sorry

lemma Model.point_comp_deck_injective [Nonempty n] (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (p : ModuliPoint E n ν)
    (L : Fin ν → AddSubgroup (RealVectors E n)) :
    Function.Injective fun u : (∀ j : Fin ν, L j ⧸ (frameLattice p.frame).addSubgroupOf (L j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by sorry

private noncomputable def solutionLattice (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) :
    AddSubgroup (RealVectors E n) :=
  (frameLattice x).comap
    (realVecAction (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E))).toAddMonoidHom

private abbrev SolutionQuotient (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) : Type :=
  solutionLattice x z β ⧸ (frameLattice x).addSubgroupOf (solutionLattice x z β)

private lemma frameLattice_le_solutionLattice_and_card {b : heckeAlgebra n ℂ 𝔑} {x : GL n (𝔸f E)}
    {z : GL n E} (hz : heckeCosetFn b (invAutInFrame z x) ≠ 0) (β : 𝓞 E) :
    frameLattice x ≤ solutionLattice x z β ∧
    (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det ≠ 0 ∧
    Nat.card (SolutionQuotient x z β) =
      ∏ σ : E →+* ℂ, σ (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det := by sorry

private structure IsFixedPair (b : heckeAlgebra n ℂ 𝔑) (α : Fin ν → 𝓞 E) (p : ModuliPoint E n ν)
    (t : GL n E × n) : Prop where

  heckeCosetFn_ne_zero : heckeCosetFn b (invAutInFrame t.fst p.frame) ≠ 0

  reflection_eq : p.reflection = markedReflection t.fst t.snd

  mem_solutionLattice (j : Fin ν) : p.markedPoint j ∈ solutionLattice p.frame t.fst (α j)

private lemma IsFixedPair.conj {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p p' : ModuliPoint E n ν} {z : GL n E} {t : GL n E × n}
    (hz : p.IsLevelIso (levelGU n 𝔑) z p') (ht : IsFixedPair b α p t) :
    IsFixedPair b α p' (z * t.fst * z⁻¹, t.snd) := by sorry

private lemma existsUnique_isFixedPair (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν}
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : heckeCosetFn b γ ≠ 0) {z : GL n E}
    (hzγ : (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    (hzℓ : ratConj z p.reflection = p.reflection)
    (hzP : ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j)) :
    ∃! t : GL n E × n,
      IsFixedPair b α p t ∧ (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ := by sorry

private lemma eval_one_localTerm {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 =
      Nat.card (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) := by sorry

private lemma isLevelIso_act_iff {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n)
    (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν} (z : GL n E) :
    (act p ⟨γ.out, hγ⟩ (2 * α)).IsLevelIso (levelGU n 𝔑) z p ↔
      (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ ∧
      ratConj z p.reflection = p.reflection ∧
      ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j) := by sorry

private lemma eval_one_localTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 ≠ 0 := by sorry

private lemma IsFixedPair.isSignedFrame {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    IsSignedFrame p.frame (markedReflection t.fst t.snd) := by sorry

open scoped Classical in

private lemma exists_isFixedPair_of_countTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {ω : E[X] → n → ℂ}
    {c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)}
    (hc : countTerm True b ω c ≠ 0) :
    ∃ p : ModuliPoint E n ν, IsFixedPair b α p c.out.snd ∧
      tripleClass 𝔑 p.frame c.out.snd = c := by sorry

private lemma Model.comp_leg_eq_of_comp_deck_eq {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    {p : ModuliPoint E n ν} {y : specOver R ℂ ⟶ X.cover i} {δ : X.deckGroup i}
    (e : X.point i p ≫ (X.deck i δ).asHom = y) :
    X.point i p ≫ X.leg i ⟦1⟧ = y ≫ X.leg i ⟦1⟧ := by sorry

private lemma Model.point_mem_range_of_class_eq (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : IsFixedPair b α p t) (ht' : IsFixedPair b α p' t')
    (h_cl : tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame t) :
    X.point i p' ∈ Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by sorry

private lemma Model.exists_isFixedPair_of_point_eq
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t : GL n E × n}
    (ht : IsFixedPair b α p t) (u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i)
    (hu : X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom = X.point i
      p') :
    ∃ t' : GL n E × n, IsFixedPair b α p' t' ∧ tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame
      t := by sorry

private lemma eq_of_isFixedPair_of_class_eq (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    {α : Fin ν → 𝓞 E} {p : ModuliPoint E n ν} {t t' : GL n E × n} (ht : IsFixedPair b α p t)
    (ht' : IsFixedPair b α p t') (h_cl : tripleClass 𝔑 p.frame t = tripleClass 𝔑 p.frame t') :
    t' = t := by sorry

private lemma IsFixedPair.ratConj_reflection_eq {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    ratConj t.fst p.reflection = p.reflection := by sorry

private lemma Model.isTangentPoly_localTerm (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E)
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n) (hγ_level : γ.out ∈ X.legIndices i)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t)
    (ht_coset : (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    {y : specOver R ℂ ⟶ X.cover i} (hy : X.point i p = y) :
    IsTangentPoly X.dimension ((algPoints ℂ (CommRingCat.of R)).map (X.leg i ⟦1⟧))
      ((algPoints ℂ (CommRingCat.of R)).map (X.leg i γ.out ≫ X.mulMap (2 * α)))
      ⟨y⟩ (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd) := by sorry

private lemma Model.bijOn_points_setOf_class_eq (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {q : (specOver R ℂ ⟶ X.cover i) → ModuliPoint E n ν}
    (hq : ∀ y : specOver R ℂ ⟶ X.cover i, X.point i (q y) = y)
    {S : Set ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ))}
    (mem_S_iff : ∀ (c : (heckeCosetFn b).support) (y : specOver R ℂ ⟶ X.cover i),
      ⟨c, ⟨y⟩⟩ ∈ S ↔ ∃ z : GL n E,
        invAutInFrame z (q y).frame = (c : GL n (𝔸f E) ⧸ levelGU n 𝔑) ∧
        ratConj z (q y).reflection = (q y).reflection ∧
        ∀ j : Fin ν, (q y).markedPoint j ∈ solutionLattice (q y).frame z (α j))
    {r : ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ)) → GL n E × n}
    (hr : ∀ s ∈ S, IsFixedPair b α (q s.snd.down) (r s) ∧
      invAutInFrame (r s).fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑))
    (r_unique : ∀ s ∈ S, ∀ t : GL n E × n, IsFixedPair b α (q s.snd.down) t ∧
      invAutInFrame t.fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑) → t = r s)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    {s ∈ S | tripleClass 𝔑 (q s.snd.down).frame (r s) = tripleClass 𝔑 p.frame t}.BijOn
      (fun s ↦ s.snd.down)
      (Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) × X.deckGroup i ↦
        X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom) := by sorry

lemma Model.isNullHecke_of_isNullFamily [Nonempty n] (h_neat : IsNeat n 𝔑)
    {b : heckeAlgebra n ℂ 𝔑} {h : ℕ}
    (h_deep : ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ α : Fin ν → 𝓞 E,
        IsNullFamily (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ X.leg i ⟦q.out⟧ ≫ X.mulMap α)
          (heckeCosetFn b) X.dimension h) :
    IsNullHecke ν h b := by sorry

end New.Variety
