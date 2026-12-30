import New.Congruences.Lifting.CupProductBound

noncomputable section

section Windows

open Finset Int

namespace New.Lift

abbrev FitsWindows (η : ℕ) (ε : ℤˣ) (b W : ℕ) (U : Finset ℤ) : Prop :=
  ∀ u ∈ U,
    (-η ≤ u ∧ u ≤ η) ∨
    ((ε : ℤ) = 1 ∧ b ≤ u ∧ u ≤ b + W) ∨
    ((ε : ℤ) = -1 ∧ b ≤ -u ∧ -u ≤ b + W)

@[grind] def raisedOrdersAtZero (t : ℤ) (a : ℕ) (u : ℤ) : ℤ := (if a = 0 then t else 0) - u

noncomputable abbrev twoWindows (n : ℕ) (c : ℤ) : Finset ℤ := Icc (-n : ℤ) n ∪ Icc (c - n) (c + n)

lemma mem_twoWindows {n : ℕ} {c y : ℤ} : y ∈ twoWindows n c ↔ |y| ≤ n ∨ |y - c| ≤ n := by sorry

def NoMultipleNear (p n : ℕ) (b : ℤ) : Prop :=
  ∀ y : ℤ, y ≠ 0 → |y| ≤ n ∨ |y - b| ≤ n ∨ |y + b| ≤ n → ¬(p : ℤ) ∣ y

lemma NoMultipleNear.eq_zero_of_dvd {p n : ℕ} {b y : ℤ} (h_gap : NoMultipleNear p n b)
    (hy : y ∈ twoWindows n b ∪ twoWindows n (-b)) (h_dvd : (p : ℤ) ∣ y) : y = 0 := by sorry

lemma card_filter_dvd_Icc_le (c : ℤ) (n : ℕ) {q : ℕ} (hq : 0 < q) :
    #{k ∈ Icc (c - n) (c + n) | (q : ℤ) ∣ k} ≤ 2 * n / q + 1 := by sorry

lemma sum_padicValInt_Icc_le {n p m H : ℕ} {c : ℤ} (hp : p.Prime) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) : ∑ k ∈ Icc (c - n) (c + n), padicValInt p k ≤ 4 * m + p.log H := by sorry

lemma sum_twoWindows_le {n p d : ℕ} {c : ℤ} (hp : p.Prime) (m H : ℕ) (hn : n ≤ p * m)
    (hH : |c| + n ≤ H) :
    ∑ k ∈ twoWindows n c, (padicValInt p k + d) ≤ 8 * m + 2 * p.log H + (4 * n + 2) * d := by sorry

end New.Lift

end Windows

namespace New.Lift.KummerChart

open Period Submodule FrobGroup Module Finset JumpLattice Pairing Equiv Fintype LinearMap Algebra

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : k.Coeffs}

abbrev tateLattice (O : Coeffs) : JumpLattice O where
  Carrier := O
  ρ := actionRep O O χ
  jumpSet _ := {-1}
  embJumps := _
  inClass := InClass.of_cyclotomic_pow 1 (by simp)
  embJumps_subset := by simp

lemma JumpLattice.mem_withOrders_raisedOrdersAtZero_of_gap {L : k.JumpLattice O}
    {i : k.Letter} {x : L.Ambient} {t h₀ : ℤ} (h₀_nonneg : 0 ≤ h₀)
    (h_gap : ∀ u ∈ L.jumpSet i, -t ≤ u → -h₀ ≤ u)
      (hx : x ∈ L.withOrders i (raisedOrdersAtZero (-t)))
    (h_deep : x ∈ invariantsMod (L.withOrders i (raisedOrdersAtZero 0))) :
    x ∈ L.withOrders i (raisedOrdersAtZero (-h₀)) := by sorry

namespace PairingSide

section Definitions

lemma stepBack_zero (i : k.Letter) : i.stepBack 0 = i := by sorry

abbrev inclKer (S : PairingSide O) : S.Hom S.extensionLattice :=
  ⟨LinearMap.inl O.O S.Carrier S.paramLattice.Carrier, by aesop (add simp extensionRep)⟩

abbrev localizedProjTrivial (S : PairingSide O) :
    S.extensionLattice.kisinLoc →ₗ[ℤ_[p]] S.trivialLattice.Ambient :=
  S.projTrivial.wittMap.restrictScalars ℤ_[p] ∘ₗ S.extensionLattice.kisinLoc.subtype.restrictScalars
    ℤ_[p]

def deepElements (S : PairingSide O) (i : k.Letter) (o : ℕ → ℤ → ℤ) :
    Submodule ℤ_[p] S.extensionLattice.kisinLoc :=
  (S.constantAt i).range.comap S.localizedProjTrivial ⊓
    (invariantsMod (S.extensionLattice.withOrders i o)).comap
      (S.extensionLattice.kisinLoc.subtype.restrictScalars ℤ_[p])

def kerWithOrders (S : PairingSide O) (i : k.Letter) (o : ℕ → ℤ → ℤ) :
    Submodule Ainf S.extensionLattice.Ambient :=
  S.extensionLattice.withOrders i o ⊓ (S.projTrivial.wittMap.restrictScalars Ainf).ker

def IsOperatorOfCost (S : PairingSide O) (e : ℕ)
    (A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc) : Prop :=
  ∀ ⦃i : k.Letter⦄ ⦃o : ℕ → ℤ → ℤ⦄ ⦃x : S.extensionLattice.kisinLoc⦄, x ∈ S.deepElements i o →
    A x - p ^ e • x ∈ locKisinPart (S.kerWithOrders i o)

abbrev SidePairing (S S' : PairingSide O) : Type := Pairing S.toGalLattice S'.toGalLattice

def pointsOver (S : PairingSide O) (c : S.paramLattice) (i : k.Letter) (e : ℕ)
    (o o' : ℕ → ℤ → ℤ) : Set S.extensionLattice.Ambient :=
  {x ∈ S.extensionLattice.kisinLoc | S.projTrivial.wittMap x = p ^ e • S.constantAt i c ∧
    x ∈ S.extensionLattice.withOrders i o ∧ x ∈ invariantsMod (S.extensionLattice.withOrders i o')}

def standardDepth (t η l a : ℕ) (u : ℤ) : ℤ :=
  -u + (if a = 0 then (t : ℤ) else 0) + if a < l then (η : ℤ) else 0

def plainDepth (t η l h₀ a : ℕ) (u : ℤ) : ℤ :=
  standardDepth t η l a u + if a = l then (h₀ : ℤ) else 0

def stopOrders (η l a : ℕ) (u : ℤ) : ℤ :=
  max (stdOrders l a u) (-u - if a < l then (η : ℤ) else 0)

def ruleBound (l t a : ℕ) (s : ℤ) : ℤ := if a < l then 1 else (if a = l then (t : ℤ) else 0) - s

def standardPoints (S : PairingSide O) (c : S.paramLattice) (i : k.Letter) (e t η l : ℕ) :
    Set S.extensionLattice.Ambient :=
  S.pointsOver c i e (raisedOrdersAtZero (-η)) (standardDepth t η l)

def stopPoints (S : PairingSide O) (c : S.paramLattice) (i : k.Letter) (e η l : ℕ) :
    Set S.extensionLattice.Ambient :=
  S.pointsOver c i e (stopOrders η l) (stopOrders η l)

structure LiesOver (S : PairingSide O) (c : S.paramLattice) (i : k.Letter) (e : ℕ)
    (x : S.extensionLattice.Ambient) : Prop where

  mem_letterPart : x ∈ S.extensionLattice.letterPart i

  projTrivial_eq : S.projTrivial.wittMap x = p ^ e • S.constantAt i c

end Definitions

variable {S S' : PairingSide O} {c : S.paramLattice} {i : k.Letter}

section Points

variable {c' : S'.paramLattice} {l κ s e e' : ℕ} {o o' o₁ o₂ o₃ : ℕ → ℤ → ℤ}
  {x w : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient} {P : S.SidePairing S'}

@[simp]
lemma wittFst_inclKer : ∀ y : S.Ambient,
    S.wittFst (S.inclKer.wittMap y) = y ∧ S.projTrivial.wittMap (S.inclKer.wittMap y) = 0 := by sorry

lemma wittPairing_wittFst_mulZeta (x : S.extensionLattice.Ambient)
    (y : S'.extensionLattice.Ambient) :
    P.wittPairing (S.wittFst (S.extensionLattice.mulZeta.wittMap x)) (S'.wittFst y) =
      P.wittPairing (S.wittFst x) (S'.wittFst (S'.extensionLattice.mulZeta.wittMap y)) := by sorry

lemma isUnit_letterTeich_sub {i j : k.Letter} (h_ne : j ≠ i) :
    IsUnit (k.letterTeich j - k.letterTeich i) := by sorry

lemma wittPairing_wittFst_eq_zero_of_ne {i j : k.Letter} (h_ne : j ≠ i)
    {x : S.extensionLattice.Ambient} {y : S'.extensionLattice.Ambient}
    (hx : x ∈ S.extensionLattice.letterPart j) (hy : y ∈ S'.extensionLattice.letterPart i) :
      P.wittPairing (S.wittFst x) (S'.wittFst y) = 0 := by sorry

lemma isSafe_sum {u : k.Letter → S.extensionLattice.Ambient}
    {v : k.Letter → S'.extensionLattice.Ambient}
    (h_letter : ∀ i : k.Letter, u i ∈ S.extensionLattice.letterPart i ∧ v i ∈
      S'.extensionLattice.letterPart i)
    (h_safe : ∀ i : k.Letter, P.IsSafe κ (u i) (v i)) :
    P.IsSafe κ (∑ i : k.Letter, u i) (∑ i : k.Letter, v i) := by sorry

lemma exists_mem_form_cocycle_eq_coboundary (W : Submodule BdRPlus BdR) {μ : S.Functional}
    (hμ : μ ∈ S.forms) (hW : ∀ t : S.Carrier, μ (DiagTensor.mk 1 t) ∈ W) (c : S.paramLattice) :
    ∃ b ∈ W, ∀ g : k.subgroup,
      μ (DiagTensor.mk 1 ((S.cocycleMap c).val g)) = toGp (g : Γ.G) • b - b := by sorry

lemma exists_linearMap_form_cocycle_eq_coboundary (W : Submodule BdRPlus BdR) {μ : S.Functional}
    (hμ : μ ∈ S.forms) (hW : ∀ t : S.Carrier, μ (DiagTensor.mk 1 t) ∈ W) :
    ∃ f : S.paramLattice →ₗ[ℤ_[p]] BdR, (∀ c : S.paramLattice, f c ∈ W) ∧
      ∀ (c : S.paramLattice) (g : k.subgroup),
        μ (DiagTensor.mk 1 ((S.cocycleMap c).val g)) = toGp (g : Γ.G) • f c - f c := by sorry

lemma exists_extend_form (W : Submodule BdRPlus BdR) {μ : S.Functional} (hμ : μ ∈ S.forms)
    (hW : ∀ t : S.Carrier, μ (DiagTensor.mk 1 t) ∈ W) :
    ∃ ν ∈ S.extensionLattice.forms,
      S.extensionLattice.ainfLattice ≤ (W.restrictScalars Ainf).comap ν ∧ ν ∘ₗ S.inclKer.wittMap =
        μ := by sorry

lemma IsOperatorOfCost.apply_mem_of_kerWithOrders_le
    {A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    {M : Submodule ℤ_[p] S.extensionLattice.kisinLoc} {x : S.extensionLattice.kisinLoc}
    (hA : S.IsOperatorOfCost e A) (h_ker_le : locKisinPart (S.kerWithOrders i o) ≤ M)
    (hx_mem : x ∈ M) (hx_deep : x ∈ S.deepElements i o) : A x ∈ M := by sorry

lemma locKisinPart_kerWithOrders_le_deepElements :
    locKisinPart (S.kerWithOrders i o) ≤ S.deepElements i o := by sorry

lemma IsOperatorOfCost.mem_deepElements
    {A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    {x : S.extensionLattice.kisinLoc} (hA : S.IsOperatorOfCost e A)
    (hx_deep : x ∈ S.deepElements i o) :
    A x ∈ S.deepElements i o := by sorry

lemma IsOperatorOfCost.comp {A B : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc}
    (hB : S.IsOperatorOfCost e' B) (hA : S.IsOperatorOfCost e A) :
      S.IsOperatorOfCost (e' + e) (B.comp A) := by sorry

lemma mem_kisinLocAinf_of_inclKer {y : S.Ambient}
    (hy : S.inclKer.wittMap y ∈ S.extensionLattice.kisinLocAinf) : y ∈ S.kisinLocAinf := by sorry

lemma mem_letterPart_of_inclKer {y : S.Ambient}
    (hy : S.inclKer.wittMap y ∈ S.extensionLattice.letterPart i) : y ∈ S.letterPart i := by sorry

lemma mem_withOrders_of_inclKer {y : S.Ambient}
    (hy : S.inclKer.wittMap y ∈ S.extensionLattice.withOrders i o) : y ∈ S.withOrders i o := by sorry

lemma mem_kisinLoc_of_inclKer {y : S.Ambient}
    (hy : S.inclKer.wittMap y ∈ S.extensionLattice.kisinLoc) : y ∈ S.kisinLoc := by sorry

lemma exists_inclKer_eq_of_kerWithOrders (hw : w ∈ S.kerWithOrders i o) :
    ∃ y ∈ S.withOrders i o,
      S.inclKer.wittMap y = w ∧ (w ∈ S.extensionLattice.kisinLoc → y ∈ S.kisinLoc) := by sorry

lemma pointsOver_nonempty_of_killsCokernel (h_kill : S.KillsCokernel i κ s) (c : S.paramLattice) :
    (S.pointsOver c i κ (raisedOrdersAtZero (-s)) (raisedOrdersAtZero (-s))).Nonempty := by sorry

def depthOperator (S : PairingSide O) (g : k.galMonoid) (υ : Ainf) :
    S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc :=
  AddMonoidHom.mk'
    (fun x ↦ S.extensionLattice.coordRetract
      (υ • ⟨k.zTauUnit⁻¹ • (g • x.1 - x.1), zTauUnit_inv_smul_sub_mem_kisinLocAinf g x.2⟩))
    (by simp [← map_add, add_sub_add_comm])

lemma depthOperator_apply (g : k.galMonoid) (υ : Ainf) (x : S.extensionLattice.kisinLoc) :
    S.depthOperator g υ x = S.extensionLattice.coordRetract
      (υ • ⟨k.zTauUnit⁻¹ • (g • x.1 - x.1), zTauUnit_inv_smul_sub_mem_kisinLocAinf g x.2⟩) := by sorry

lemma depthOperator_mem_withOrders (g : k.galMonoid) (υ : Ainf) {x : S.extensionLattice.kisinLoc}
    (hx_deep : g • x.1 - x.1 ∈ S.extensionLattice.withOrders i o) :
    (S.depthOperator g υ x).1 ∈ S.extensionLattice.withOrders i o := by sorry

lemma projTrivial_depthOperator_eq_zero (g : k.galMonoid) (υ : Ainf)
    {x : S.extensionLattice.kisinLoc} (hx_over : S.projTrivial.wittMap x.1 = S.constantAt i c) :
    S.projTrivial.wittMap (S.depthOperator g υ x).1 = 0 := by sorry

lemma depthOperator_mem_kerWithOrders (g : k.galMonoid) (υ : Ainf) {x : S.extensionLattice.kisinLoc}
    (hx : x ∈ S.deepElements i o) :
    S.depthOperator g υ x ∈ locKisinPart (S.kerWithOrders i o) := by sorry

lemma exists_isOperatorOfCost_mem_hodgeFil_succ (S : PairingSide O) (a : ℕ) (n : ℤ) :
    ∃ B : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (cost a n) B ∧
      ∀ x : S.extensionLattice.kisinLoc, ∀ μ ∈ S.extensionLattice.forms,
        (∀ g : k.galMonoid, valueAt a μ (g • x.val - x.val) ∈ hodgeFil n) →
        ∀ g : k.galMonoid, valueAt a μ (g • (B x).val - (B x).val) ∈ hodgeFil (n + 1) := by sorry

lemma exists_isOperatorOfCost_and_mem_deepElements (I : Finset ((_ : ℕ) × ℤ)) :
    ∃ A : S.extensionLattice.kisinLoc →+ S.extensionLattice.kisinLoc,
      S.IsOperatorOfCost (∑ q ∈ I, cost q.1 q.2) A ∧
      ∀ ⦃i : k.Letter⦄ ⦃o : ℕ → ℤ → ℤ⦄ ⦃x : S.extensionLattice.kisinLoc⦄, x ∈ S.deepElements i o →
        ∀ o' : ℕ → ℤ → ℤ,
          (∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ n : ℤ, o a u ≤ n → n < o' a u → ⟨a, n⟩ ∈ I) →
          A x ∈ S.deepElements i o' := by sorry

lemma pointsOver_nonempty_of_costs {e e' : ℕ} {depth depth' orders : ℕ → ℤ → ℤ}
    {x : S.extensionLattice.Ambient} (hx : x ∈ S.pointsOver c i e orders depth)
    (I : Finset ((_ : ℕ) × ℤ))
    (cover : ∀ a : ℕ, ∀ u ∈ S.jumpSet (i.stepBack a), ∀ n : ℤ,
      depth a u ≤ n → n < depth' a u → ⟨a, n⟩ ∈ I)
    (h_cost : e + ∑ q ∈ I, cost q.1 q.2 ≤ e') :
    (S.pointsOver c i e' (improvedOrders orders depth') depth').Nonempty := by sorry

lemma zTauUnit_inv_smul_sub_mem_kerWithOrders (hx : x ∈ S.pointsOver c i e o₁ o) (g : k.galMonoid) :
    k.zTauUnit⁻¹ • (g • x - x) ∈ S.kerWithOrders i o := by sorry

lemma sub_mem_kerWithOrders_of_pointsOver (hx : x ∈ S.pointsOver c i e o₁ o)
    (hw : w ∈ S.pointsOver c i e o₂ o₃) : w - x ∈ S.kerWithOrders i (o₁ ⊓ o₂) := by sorry

lemma phi_pow_smul_mem_pointsOver (hw : w ∈ S.pointsOver c (i.stepBack l) e o o') :
    φ ^ l • w ∈ S.pointsOver c i e (shiftedOrders l 0 o) (shiftedOrders l 1 o') := by sorry

lemma wittPairing_constantAt_one (i : k.Letter) (w : S.Ambient) :
    JumpLattice.wittPairing (C := S.kerLattice) (.lsmul O S.Carrier)
      (P.tateDualSide.constantAt i 1) w = S.letterProj i w := by sorry

lemma map_wittPairing_extensionForm (n : P.tateDualSide.extensionLattice.Ambient) (w : S.Ambient)
    (y : S'.Ambient) :
    DiagTensor.map (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp)
        (JumpLattice.wittPairing (C := tateLattice O) P.extensionForm n
          (JumpLattice.wittPairing (C := S.tensorLattice S')
            (TensorProduct.mk O S.Carrier S'.Carrier) w y)) =
      P.wittPairing (JumpLattice.wittPairing (C := S.kerLattice) (.lsmul O S.Carrier)
        (P.tateDualSide.projTrivial.wittMap n) w) y := by sorry

end Points

end PairingSide

end New.Lift.KummerChart

end
