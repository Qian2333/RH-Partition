import Lib.Weil.Construction.AdelicRepresentation
import Lib.Weil.Fock.PolynomialVectors
import Lib.Weil.MixedModel.SchwartzBruhat

noncomputable section

namespace New.Space

section Projections

open MeasureTheory Matrix Set AddChar Prod Heisenberg Rep Gf Circle Fock stdLattice _root_.Sum
  OrthogonalSum Set.Sum IsVacuum

variable {E : Type*} [Field E] [CMType E] [WeilData E] {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} (V : Space E n s) {S : Set (FinPlace E)}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (v : Model (realHeisenberg (realSigns E s))) (w : Model (realHeisenberg (realSigns E s)))
  (f f' : 𝒮 V) (L : 𝒮 V →L[ℂ] Y)

@[simp]
lemma heisenbergRep_left_rho (y : NumberField.InfinitePlace E × n → ℂ) :
    (V.heisenbergRep.left (adelicSum E s)).ρ y = V.ϱ (realVec y) := by sorry

lemma heisenbergRep_right_rho (y : n → 𝔸f E) :
    (V.heisenbergRep.right (adelicSum E s)).ρ y = V.ϱ (finVec y) := by sorry

lemma rho_finVec_rho_finVec (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.ϱ (finVec x) (V.ϱ (finVec y) f) =
      selfDualAddChar E (half * star y ⬝ᵥ x) • V.ϱ (finVec (x + y)) f := by sorry

lemma finHeisenbergOp_finHeisenbergOp (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.finHeisenbergOp x (V.finHeisenbergOp y f) =
      selfDualAddChar E (star traceOneAdele * star y ⬝ᵥ x) • V.finHeisenbergOp (x + y) f := by sorry

lemma dataInner_finHeisenbergOp (x : n → 𝔸f E) (f f' : 𝒮 V) :
    V.dataInner (V.finHeisenbergOp x f) (V.finHeisenbergOp x f') = V.dataInner f f' := by sorry

omit [DecidableEq n] in

@[simp]
lemma semichar_ne_zero (x : n → 𝔸f E) : semichar x ≠ 0 := by sorry

lemma exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (y : n → 𝔸f E) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧ V.finHeisenbergOp y = ζ • V.ϱ (finVec y) := by sorry

lemma finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero {y : n → 𝔸f E} (hy : star y ⬝ᵥ y = 0) :
    V.finHeisenbergOp y = V.ϱ (finVec y) := by sorry

lemma rho_swap (x y : n → 𝔸 E) (f : 𝒮 V) :
    V.ϱ x (V.ϱ y f) = (adelicHeisenberg E s).β x y ^ 2 • V.ϱ y (V.ϱ x f) := by sorry

lemma rho_integrated {y : n → 𝔸 E} (hy : ∀ i : n, (y i).fst = 0) :
    V.ϱ y (V.integrated v f) = V.integrated v (V.ϱ y f) := by sorry

lemma integrated_realHeisenbergOp (y : NumberField.InfinitePlace E × n → ℂ)
    (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    V.integrated (realHeisenbergOp y v) f = V.ϱ (realVec y) (V.integrated v f) := by sorry

lemma rho_integrated_realCoord (y : n → 𝔸 E) (v : Model (realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.ϱ y (V.integrated v f) =
      V.integrated (realHeisenbergOp (realCoord y) v) (V.ϱ (fun i : n ↦ (0, (y i).snd)) f) := by sorry

lemma exists_rho_integrated_eq (y : n → 𝔸 E) (v : Model (realHeisenberg (realSigns E s))) :
    ∃ w : Model (realHeisenberg (realSigns E s)), ∀ f : 𝒮 V,
      V.ϱ y (V.integrated v f) = V.integrated w (V.finHeisenbergOp (finCoord y) f) := by sorry

omit [Fintype n] [DecidableEq n] in

lemma _root_.New.mulVec_finVec {n₁ : Type*} [Fintype n₁] (m : Matrix n n₁ (𝔸 E)) (y : n₁ → 𝔸f E) :
    m *ᵥ finVec y = finVec ((m.map fun a : 𝔸 E ↦ a.snd) *ᵥ y) := by sorry

omit [WeilData E] in

private lemma adeleMatrix_map_snd (g : G E s) :
    (g.adeleMatrix.map fun a : 𝔸 E ↦ a.snd) = (g.snd : Matrix n n (𝔸f E)) := by sorry

@[simp]
lemma omega_finHeisenbergOp (g : G E s) (x : n → 𝔸f E) (f : 𝒮 V) :
    V.ω g (V.finHeisenbergOp x f) = V.finHeisenbergOp (g.snd *ᵥ x) (V.ω g f) := by sorry

omit [WeilData E] in
@[simp]
lemma idem_univ : idem univ = (1 : 𝔸f E) := by sorry

omit [WeilData E] in

lemma _root_.New.Gf.mulVec_mem_integralBox (g : Gf E n)
    (hg : ∀ w ∈ S, Gf.atPlace w g ∈ localIntGL n w) {x : n → 𝔸f E} :
    (g : Matrix n n (𝔸f E)) *ᵥ x ∈ integralBox n S ↔ x ∈ integralBox n S := by sorry

lemma map_projOn_eq_integral (f : 𝒮 V) :
    L (V.projOn S f) =
      ∫ y : n → 𝔸f E in stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f)
        ∂latticeMeasure E n := by sorry

lemma projOn_eq_integral (f : 𝒮 V) :
    V.projOn S f =
      ∫ y : n → 𝔸f E in stdLattice E n, V.finHeisenbergOp (idem S.conjClosure • y) f
        ∂latticeMeasure E n := by sorry

lemma map_projOn {f : 𝒮 V} {F : (n → 𝔸f E) → Y}
    (hF : ∀ y ∈ stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f) = F y) :
    L (V.projOn S f) = ∫ y : n → 𝔸f E in stdLattice E n, F y ∂latticeMeasure E n := by sorry

@[simp] lemma projOn_rho {y : n → 𝔸 E} (hy : ∀ i : n, ∀ w ∈ S.conjClosure, (y i).snd w = 0)
    (f : 𝒮 V) :
    V.projOn S (V.ϱ y f) = V.ϱ y (V.projOn S f) := by sorry

@[simp]
lemma projOn_integrated : V.projOn S (V.integrated v f) = V.integrated v (V.projOn S f) := by sorry

@[simp]
lemma integrated_integrated : V.integrated v (V.integrated w f) = w 0 • V.integrated v f := by sorry

lemma omega_integrated (g : G E s) (v : Model (realHeisenberg (realSigns E s))) (f : 𝒮 V) :
    V.ω g (V.integrated v f) = V.integrated (realWeil (blockU g.fst) v) (V.ω g.snd f) := by sorry

lemma dataInner_vacElem_smul_vacElem :
    V.dataInner V.vacElem f • V.vacElem = V.projReal (V.projOn univ f) := by sorry

lemma integrated_finHeisenbergOp (y : n → 𝔸f E) (v : Model (realHeisenberg (realSigns E s)))
    (f : 𝒮 V) :
    V.integrated v (V.finHeisenbergOp y f) = V.finHeisenbergOp y (V.integrated v f) := by sorry

lemma finHeisenbergOp_comm (x y : n → 𝔸f E) (f : 𝒮 V) :
    V.finHeisenbergOp x (V.finHeisenbergOp y f) =
      selfDualAddChar E (Star.star y ⬝ᵥ x) • V.finHeisenbergOp y (V.finHeisenbergOp x f) := by sorry

@[local simp] lemma finHeisenbergOp_add {x y : n → 𝔸f E} (hx : x ∈ stdLattice E n)
    (hy : y ∈ stdLattice E n) (f : 𝒮 V) :
    V.finHeisenbergOp (x + y) f = V.finHeisenbergOp x (V.finHeisenbergOp y f) := by sorry

lemma map_projOn_eq_const {f : 𝒮 V} {c : Y}
    (hc : ∀ y ∈ stdLattice E n, L (V.finHeisenbergOp (idem S.conjClosure • y) f) = c) :
    L (V.projOn S f) = c := by sorry

lemma finHeisenbergOp_projOn {y : n → 𝔸f E} (hy : y ∈ stdLattice E n) (f : 𝒮 V) :
    V.finHeisenbergOp (idem S.conjClosure • y) (V.projOn S f) = V.projOn S f := by sorry

lemma dataInner_projOn : V.dataInner (V.projOn S f) f' = V.dataInner f (V.projOn S f') := by sorry

lemma val_eq_dataInner_rho_vacElem (f : 𝒮 V) (y : n → 𝔸 E) :
    f.val y = V.dataInner (V.ϱ y V.vacElem) f := by sorry

open scoped Classical in

lemma dataInner_finHeisenbergOp_vacElem_vacElem (y : n → 𝔸f E) :
    V.dataInner (V.finHeisenbergOp y V.vacElem) V.vacElem =
      if y ∈ stdLattice E n then 1 else 0 := by sorry

@[simp] lemma finHeisenbergOp_vacElem {V : Space E n s} {y : n → 𝔸f E} (hy : y ∈ stdLattice E n) :
    V.finHeisenbergOp y V.vacElem = V.vacElem := by sorry

@[simp]
lemma projOn_vacElem : V.projOn S V.vacElem = V.vacElem := by sorry

@[simp]
lemma projReal_vacElem : V.projReal V.vacElem = V.vacElem := by sorry

lemma dataInner_omega_left (g : G E s) (f f' : 𝒮 V) :
    V.dataInner (V.ω g f) f' = V.dataInner f (V.ω g⁻¹ f') := by sorry

omit [DecidableEq n] in

private lemma boxIndicator_eq_integral_selfDualAddChar (T : Set (FinPlace E)) (y : n → 𝔸f E) :
    boxIndicator n T y = ∫ x : n → 𝔸f E in stdLattice E n,
      selfDualAddChar E (star (idem T • y) ⬝ᵥ x) ∂latticeMeasure E n := by sorry

lemma projOn_finHeisenbergOp {f : 𝒮 V} (hf_fix : V.projOn S f = f) (y : n → 𝔸f E) :
    V.projOn S (V.finHeisenbergOp y f) =
      boxIndicator n S.conjClosure y • V.finHeisenbergOp y f := by sorry

lemma exists_rho_vacElem_eq_integrated (y : n → 𝔸 E) :
    ∃ w : Model (realHeisenberg (realSigns E s)),
      V.ϱ y V.vacElem = V.integrated w (V.finHeisenbergOp (finCoord y) V.vacElem) := by sorry

open scoped Classical in

lemma projOn_finHeisenbergOp_vacElem (y : n → 𝔸f E) :
    V.projOn S (V.finHeisenbergOp y V.vacElem) =
      if y ∈ integralBox n S.conjClosure then V.finHeisenbergOp y V.vacElem else 0 := by sorry

lemma dataInner_finHeisenbergOp_vacElem_eq_zero_of_sub_notMem {y y' : n → 𝔸f E}
    (h_sub : y - y' ∉ stdLattice E n) :
    V.dataInner (V.finHeisenbergOp y V.vacElem) (V.finHeisenbergOp y' V.vacElem) = 0 := by sorry

open scoped Classical in

lemma dataInner_finHeisenbergOp_rep_vacElem {r : (n → 𝔸f E) ⧸ stdLattice E n → n → 𝔸f E}
    (hr : ∀ q : (n → 𝔸f E) ⧸ stdLattice E n, (r q : (n → 𝔸f E) ⧸ stdLattice E n) = q)
    (q q' : (n → 𝔸f E) ⧸ stdLattice E n) :
    V.dataInner (V.finHeisenbergOp (r q) V.vacElem) (V.finHeisenbergOp (r q') V.vacElem) =
      if q = q' then 1 else 0 := by sorry

lemma projOn_val (f : 𝒮 V) (y : n → 𝔸 E) :
    (V.projOn S f).val y = boxIndicator n S.conjClosure (finCoord y) * f.val y := by sorry

lemma projOn_empty (f : 𝒮 V) : V.projOn ∅ f = f := by sorry

lemma projOn_union {S' : Set (FinPlace E)} (f : 𝒮 V) :
    V.projOn (S ∪ S') f = V.projOn S (V.projOn S' f) := by sorry

lemma projOn_projOn (f : 𝒮 V) : V.projOn S (V.projOn S f) = V.projOn S f := by sorry

lemma omega_projOn {g : G E s} (hg : ∀ w ∈ S, g.snd.atPlace w ∈ localIntGL n w) (f : 𝒮 V) :
    V.ω g (V.projOn S f) = V.projOn S (V.ω g f) := by sorry

lemma map_eq_zero_of_map_integrated_eq_zero {f : 𝒮 V} (hf_fix : V.projOn S f = f) {L : 𝒮 V →L[ℂ] Y}
    (hL : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × n) ℂ) (y : n → 𝔸f E),
      (∀ i : n, ∀ w ∈ S.conjClosure, y i w = 0) →
      L (V.integrated (polyVector (realSigns E s) P) (V.finHeisenbergOp y V.vacElem)) = 0) :
    L f = 0 := by sorry

@[local simp] lemma projOn_omega {g : Gf E n} {f : 𝒮 V} (hg : g ∈ supportedOn n S)
    (hf_fix : V.projOn S f = f) :
    V.projOn S (V.ω g f) = (finMultiplier g⁻¹)⁻¹ • f := by sorry

lemma omega_eq_self_of_mem_stdLevel {g : Gf E n} {f : 𝒮 V} (hg : g ∈ supportedOn n S)
    (hf_fix : V.projOn S f = f) (hk : g ∈ stdLevel E n) : V.ω g f = f := by sorry

lemma omega_vacElem {g : Gf E n} :
    V.ω g V.vacElem = finMultiplier g • V.ω g (V.projOn univ (V.ω ↑g⁻¹ V.vacElem)) := by sorry

lemma finHeisenbergOp_mulVec_add_vacElem {g : Gf E n} {x y : n → 𝔸f E} (hx : x ∈ stdLattice E n)
    (hy : y ∈ stdLattice E n) (hgy : g *ᵥ y ∈ stdLattice E n) :
    V.finHeisenbergOp (g *ᵥ (x + y)) V.vacElem = V.finHeisenbergOp (g *ᵥ x) V.vacElem := by sorry

lemma finHeisenbergOp_mulVec_out_vacElem {g : Gf E n}
    {q : stdLattice E n ⧸
      ((stdLattice E n).comap (g : Matrix n n (𝔸f E)).mulVecLin).addSubgroupOf (stdLattice E n)}
    {x : stdLattice E n} (hx : QuotientAddGroup.mk x = q) :
    V.finHeisenbergOp (g *ᵥ q.out.val) V.vacElem = V.finHeisenbergOp (g *ᵥ x.val) V.vacElem := by sorry

lemma omega_vacElem_sum {g : Gf E n} :
    V.ω g V.vacElem =
      (finMultiplier g / ‖finMultiplier g‖ ^ 2) •
        ∑ᶠ q : stdLattice E n ⧸
            ((stdLattice E n).comap (g : Matrix n n (𝔸f E)).mulVecLin).addSubgroupOf
              (stdLattice E n),
          V.finHeisenbergOp (g *ᵥ q.out.val) V.vacElem := by sorry

end Projections

section FinitePart

open Matrix Submodule Set stdLattice IsLocallyConstant Filter

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} {f : 𝒮 V} (x : n → 𝔸f E)

noncomputable def finitePart (V : Space E n s) : Submodule ℂ (𝒮 V) :=
  span ℂ (range fun z ↦ V.finHeisenbergOp z V.vacElem)

@[simp]
lemma vacElem_mem_finitePart : V.vacElem ∈ V.finitePart := by sorry

lemma finHeisenbergOp_mem_finitePart (hf : f ∈ V.finitePart) :
    V.finHeisenbergOp x f ∈ V.finitePart := by sorry

variable (V) in

lemma span_finHeisenbergOp_rep_vacElem {r : (n → 𝔸f E) ⧸ stdLattice E n → n → 𝔸f E}
    (hr : ∀ q : (n → 𝔸f E) ⧸ stdLattice E n, (r q : (n → 𝔸f E) ⧸ stdLattice E n) = q) :
    span ℂ (range fun q : (n → 𝔸f E) ⧸ stdLattice E n ↦ V.finHeisenbergOp (r q) V.vacElem) =
      V.finitePart := by sorry

lemma rho_finVec_mem_finitePart (hf : f ∈ V.finitePart) : V.ϱ (finVec x) f ∈ V.finitePart := by sorry

@[simp]
lemma projReal_eq_self_of_mem_finitePart (hf : f ∈ V.finitePart) : V.projReal f = f := by sorry

lemma isLocallyConstant_rho_finVec (hf_mem : f ∈ V.finitePart) :
    IsLocallyConstant fun x : n → 𝔸f E ↦ V.ϱ (finVec x) f := by sorry

lemma projOn_mem_finitePart {S : Set (FinPlace E)} (hf : f ∈ V.finitePart) :
    V.projOn S f ∈ V.finitePart := by sorry

lemma omega_mem_finitePart (g : Gf E n) (hf : f ∈ V.finitePart) : V.ω (1, g) f ∈ V.finitePart := by sorry

lemma exists_eq_smul_omega_vacElem {g : Gf E n} (hf : f ∈ V.finitePart)
    (h_fix : ∀ y ∈ stdLattice E n, V.finHeisenbergOp ((g : Matrix n n (𝔸f E)) *ᵥ y) f = f) :
    ∃ c : ℂ, f = c • V.ω (1, g) V.vacElem := by sorry

lemma eventually_omega_eq_self (hf : f ∈ V.finitePart) :
    ∀ᶠ k : Gf E n in nhds 1, V.ω (1, k) f = f := by sorry

attribute [irreducible] finitePart

end FinitePart

end New.Space

namespace New

end New

end
