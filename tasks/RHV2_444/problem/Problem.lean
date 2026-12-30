import Lib.PadicHodge.Kisin.Modules
import Lib.PadicHodge.Kisin.PeriodMatrixFrame
import Lib.PadicHodge.RadiusLemma

section FrameTheorem

namespace New.Lift.KummerChart.JumpLattice

open Period Pointwise Submodule Set FrobGroup Module FaithfulSMul Matrix Algebra MulSemiringAction
  Finset LinearMap TensorProduct algebraMap
open Chart hiding φ

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O}

lemma exists_functional_extend (f : Rep.of (overZp L.ρ) →ₗ[ℤ_[p]] BdR) :
    ∃ μ : L.Functional, ∀ t : Rep.of (overZp L.ρ), μ (DiagTensor.mk 1 t) = f t := by sorry

lemma equivariant_iff_basisValues {μ : L.Functional} {g : GroupOverGp.G}
    {A : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BdR}
    {μ' : L.Functional} (hA : IsUnit A)
    (h_cocycle : (repMatrix L.ρ (finBasis ℤ_[p] L.Carrier) g).map (algebraMap ℤ_[p] BdR) *
      A.map (fun x : BdR ↦ toGp g • x) = A) :
    (∀ t : L.Carrier, μ' (DiagTensor.mk 1 (L.ρ g t)) = toGp g • μ (DiagTensor.mk 1 t)) ↔
      basisValues μ' ᵥ* A = toGp g • basisValues μ ᵥ* A := by sorry

lemma kisinAinf_le_fracSpan : L.kisinAinf ≤ L.fracSpan := by sorry

instance : IsTorsionFree Ainf L.Ambient := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let parameters : Array String := #["p", "inst._@.Lib.PadicHodge.Kisin.FrameTheorem.3248247913._hygCtx._hyg.5", "Γ", "k", "O", "L"]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    for binder in (← Lean.getLCtx) do
      if parameters.contains binder.userName.toString &&
          ((← Lean.getLCtx).findFromUserName? binder.userName).any (·.fvarId == binder.fvarId) then
        goal ← goal.assert .anonymous binder.type binder.toExpr
    Lean.Elab.Tactic.replaceMainGoal [goal]
  sorry

private noncomputable def latticeVec (L : JumpLattice O) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf (DiagTensor.mk 1 ∘ finBasis ℤ_[p] L.Carrier)

private lemma ainfLattice_eq_range_latticeVec : L.ainfLattice = (latticeVec L).range := by sorry

private noncomputable def frobPowToBdR (m : ℕ) : Bmax →+* BdR :=
  (algebraMap Bmax BdR).comp (toRingHom FrobGal Bmax (.ofAdd m, 1))

private structure Frame (L : JumpLattice O) where

  M : GL (Fin (finrank ℤ_[p] L.Carrier)) Bmax

  U : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus

  v : Ainfˣ

  isPeriodMatrixOf : k.chart.IsPeriodMatrixOf ((overZp L.ρ).comp k.subgroup.subtype) L.jumpBound
    L.jumpBound (finBasis ℤ_[p] L.Carrier) M.val U v

  Q : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf

  Q' : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf

  Z : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus

  Y : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) BPlus

  B : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) k.S

  Q_mul_Q' : Q * Q' = tau ^ (L.jumpBound + L.jumpBound) • 1

  Z_mem : ∀ i j : Fin (finrank ℤ_[p] L.Carrier), Z i j ∈ k.bicommutant

  U_mul_Z : U * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • Q.map ainfToBPlus

  Y_mul_Z : Y * Z = k.E.val ^ (L.jumpBound + L.jumpBound) • 1

  map_frobEnd_Q : Q.map frobEnd = v ^ L.jumpBound • (Q * B.map (↑))

  exists_smul_Z : ∀ g : Gp p, k.FixesThetaZ g →
    ∃ G : Matrix (Fin (finrank ℤ_[p] L.Carrier)) (Fin (finrank ℤ_[p] L.Carrier)) Ainf,
      g • Z = Z * G.map ainfToBPlus

  n : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient

  tau_pow_smul_n (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ^ L.jumpBound • n i = latticeVec L (Qᵀ i)

private lemma nonempty_frame : Nonempty (Frame L) := by sorry

namespace Frame

private noncomputable def comb (F : Frame L) (m : ℕ) :
    (Fin (finrank ℤ_[p] L.Carrier) → Ainf) →ₗ[Ainf] L.Ambient :=
  Fintype.linearCombination Ainf ((fun x : L.Ambient ↦ φ • x)^[m] ∘ F.n)

private lemma smul_comb_eq_latticeVec (F : Frame L) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (φ ^ m • tau ^ L.jumpBound) • F.comb m t =
      latticeVec L (F.Q.map (fun r : Ainf ↦ φ ^ m • r) *ᵥ t) := by sorry

private lemma tau_pow_smul_sum_eq_latticeVec (F : Frame L)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    tau ^ L.jumpBound • ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i =
      latticeVec L (F.Q *ᵥ t) := by sorry

private lemma mem_forms_iff (F : Frame L) (m : ℕ) {μ : L.Functional} :
    μ ∈ L.forms ↔ ∀ (g : k.subgroup) (ν : Fin (finrank ℤ_[p] L.Carrier)),
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν =
        (toGp g.val • basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν := by sorry

private lemma coord_mem_hodgeFil_zero_and_mem_valueField (F : Frame L) (m : ℕ) {μ : L.Functional}
    (hμ : μ ∈ L.forms) (ν : Fin (finrank ℤ_[p] L.Carrier)) :
    (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ hodgeFil 0 ∧
      (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν ∈ valueField 0 := by sorry

private lemma frobE_pow_smul_apply_comb (F : Frame L) (μ : L.Functional) (m : ℕ)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    (k.frobE m).val ^ L.jumpBound • μ (F.comb m t) =
      basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M ⬝ᵥ
        (↑) ∘ (F.Z.map frobEnd^[m] *ᵥ ainfToBPlus ∘ t) := by sorry

private lemma frobE_pow_mul_apply_smul_n (F : Frame L) (μ : L.Functional) (m : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    algebraMap Ainf BdR (k.frobE m).val ^ L.jumpBound * μ (φ ^ m • F.n i) =
      ∑ ν : Fin (finrank ℤ_[p] L.Carrier), (basisValues μ ᵥ* (frobPowToBdR m).mapMatrix F.M) ν *
        algebraMap BPlus BdR (frobEnd^[m] (F.Z ν i)) := by sorry

private lemma n_mem_kisinAinf (F : Frame L) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    F.n i ∈ L.kisinAinf := by sorry

private lemma phi_pow_smul_n_mem_valueFieldPoints (F : Frame L) (l : ℕ)
    (i : Fin (finrank ℤ_[p] L.Carrier)) :
    φ ^ l • F.n i ∈ L.valueFieldPoints (L.frobKisinAinf l) := by sorry

private lemma phiInvToBdR_frobE_pow_mul_mem_of_forall_crysForms (F : Frame L) (m : ℕ)
    (W : Submodule BPlus BdR) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (hW : ∀ μ ∈ L.crysForms, μ (F.comb m t) ∈ W) (i : Fin (finrank ℤ_[p] L.Carrier)) :
    phiInvToBdR 0 (k.frobE m ^ (L.jumpBound + L.jumpBound) * t i) ∈ W := by sorry

private lemma exists_comb_eq_tau_pow_smul_of_mem_ainfLattice (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) :
    ∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = tau ^ L.jumpBound • x := by sorry

private lemma sum_map_smul_eq_zero_of_sum_smul_eq_zero (F : Frame L) (f : Ainf →ₗ[k.S] k.S)
    {ι : Type} [Fintype ι] (v : ι → L.Ambient) (c : ι → Ainf)
    (hv : ∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan) (hc : ∑ i : ι, c i • v i = 0) :
    ∑ i : ι, f (c i) • v i = 0 := by sorry

private lemma exists_smul_comb_eq_of_dvd (F : Frame L) (w : Ainf)
    (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) (hw : ∀ i : Fin (finrank ℤ_[p] L.Carrier), w ∣ t i) :
    ∃ u : Fin (finrank ℤ_[p] L.Carrier) → Ainf, w • F.comb 0 u = F.comb 0 t := by sorry

private lemma comb_phi_pow_smul (F : Frame L) (m : ℕ) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb m (fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ φ ^ m • t i) = φ ^ m • F.comb 0 t := by sorry

private lemma tau_dvd_of_forall_crysForms (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf)
    (ht : ∀ m : ℕ, ∀ μ ∈ L.crysForms, μ (φ ^ (m + 1) • F.comb 0 t) ∈ hodgeFil 1)
    (i : Fin (finrank ℤ_[p] L.Carrier)) : tau ∣ t i := by sorry

private lemma exists_comb_eq_of_exists_comb_eq_tau_pow_smul (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) (N : ℕ) :
    (∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = tau ^ N • x) →
      ∃ t : Fin (finrank ℤ_[p] L.Carrier) → Ainf, F.comb 0 t = x := by sorry

private lemma span_n_eq_kisinAinf (F : Frame L) : span Ainf (Set.range F.n) = L.kisinAinf := by sorry

private lemma span_phi_pow_smul_n_eq_valueFieldPoints (F : Frame L) (l : ℕ) :
    span k.S (Set.range fun i : Fin (finrank ℤ_[p] L.Carrier) ↦ φ ^ l • F.n i) =
      L.valueFieldPoints (L.frobKisinAinf l) := by sorry

private lemma linearIndependent_n (F : Frame L) : LinearIndependent Ainf F.n := by sorry

private lemma comb_zero_apply (F : Frame L) (t : Fin (finrank ℤ_[p] L.Carrier) → Ainf) :
    F.comb 0 t = ∑ i : Fin (finrank ℤ_[p] L.Carrier), t i • F.n i := by sorry

private lemma span_n_eq_kisinModule (F : Frame L) : span k.S (Set.range F.n) = L.kisinModule := by sorry

private lemma pow_smul_mem_span_of_mem_valueFieldPoints (F : Frame L) {l A δ : ℕ}
    (hl : 3 * k.e ≤ p ^ l) (hA : k.e * A ≤ p ^ l * δ) {x : L.Ambient}
    (hx : x ∈ L.valueFieldPoints (L.frobKisinAinf l)) :
    p ^ (4 * δ) • x ∈ span k.S
      {y ∈ L.valueFieldPoints (L.frobKisinAinf l) |
        ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g.val • μ y - μ y ∈ hodgeFil A} := by sorry

private lemma exists_mem_bicommutant_of_mem_kisinModule (F : Frame L) {μ : L.Functional}
    (hμ_crys : μ ∈ L.crysForms) {y : L.Ambient} (hy : y ∈ L.kisinModule) :
    ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s := by sorry

private lemma mem_smul_kisinAinf_of_forall_crysForms (F : Frame L) (d : Ainf)
    (hd : ∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r)
    {x : L.Ambient} (hx : x ∈ L.kisinAinf) {n : ℕ}
    (h_forms : ∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) :
    x ∈ d • L.kisinAinf := by sorry

private lemma tau_pow_smul_mem_ainfLattice_of_mem_kisinAinf (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) : tau ^ L.jumpBound • x ∈ L.ainfLattice := by sorry

private lemma tau_pow_smul_mem_kisinAinf_of_mem_ainfLattice (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) : tau ^ L.jumpBound • x ∈ L.kisinAinf := by sorry

private lemma frobEUnit_pow_smul_phi_smul_mem_kisinModule (F : Frame L) {x : L.Ambient}
    (hx : x ∈ L.kisinModule) : k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule := by sorry

end Frame

structure FrameProperties (L : JumpLattice O) : Prop where

  sum_map_smul_eq_zero :
    ∀ (f : Ainf →ₗ[k.S] k.S) {ι : Type} [Fintype ι] (v : ι → L.Ambient) (c : ι → Ainf),
      (∀ i : ι, v i ∈ L.valueFieldPoints L.fracSpan) →
        ∑ i : ι, c i • v i = 0 → ∑ i : ι, f (c i) • v i = 0

  pow_smul_mem_span_of_mem_valueFieldPoints :
    ∀ l A δ : ℕ, 3 * k.e ≤ p ^ l → k.e * A ≤ p ^ l * δ →
      ∀ x ∈ L.valueFieldPoints (L.frobKisinAinf l),
        p ^ (4 * δ) • x ∈ span k.S
          {y ∈ L.valueFieldPoints (L.frobKisinAinf l) |
            ∀ μ ∈ L.forms, ∀ g : k.subgroup, toGp g.val • μ y - μ y ∈ hodgeFil A}

  kisinAinf_eq_span_kisinModule : L.kisinAinf = span Ainf (L.kisinModule : Set L.Ambient)

  exists_mem_bicommutant_pow_smul_eq :
    ∀ μ ∈ L.crysForms, ∀ y ∈ L.kisinModule,
      ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s

  mem_smul_kisinAinf_of_forall_crysForms :
    ∀ d : Ainf, (∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r) →
      ∀ x ∈ L.kisinAinf, ∀ n : ℕ,
        (∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) →
          x ∈ d • L.kisinAinf

  tau_pow_smul_mem_ainfLattice : ∀ x ∈ L.kisinAinf, tau ^ L.jumpBound • x ∈ L.ainfLattice

  tau_pow_smul_mem_kisinAinf : ∀ x ∈ L.ainfLattice, tau ^ L.jumpBound • x ∈ L.kisinAinf

  frobEUnit_pow_smul_phi_smul_mem_kisinModule :
    ∀ x ∈ L.kisinModule, k.frobEUnit 0 ^ L.jumpBound • φ • x ∈ L.kisinModule

  exists_span_eq_kisinModule_linearIndependent :
    ∃ v : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient,
      span k.S (Set.range v) = L.kisinModule ∧
      span Ainf (Set.range v) = L.kisinAinf ∧
      LinearIndependent Ainf v

theorem frame_theorem : FrameProperties L := by sorry

lemma kisinAinf_eq_span_kisinModule : L.kisinAinf = span Ainf (L.kisinModule : Set L.Ambient) := by sorry

lemma exists_mem_bicommutant_pow_smul_eq_of_mem_kisinModule {μ : L.Functional}
    (hμ : μ ∈ L.crysForms) {y : L.Ambient} (hy : y ∈ L.kisinModule) :
    ∃ s ∈ k.bicommutant, k.E.val ^ L.jumpBound • μ y = algebraMap BPlus BdR s := by sorry

lemma mem_smul_kisinAinf_of_crysForms {d : Ainf}
    (h_cancel : ∀ {m : ℕ} {r : Ainf}, ainfToBPlus d ∣ ainfToBPlus (k.E.val ^ m * r) → d ∣ r)
    {x : L.Ambient} (hx : x ∈ L.kisinAinf) {n : ℕ}
    (h_val : ∀ μ ∈ L.crysForms, k.E.val ^ n • μ x ∈ BPlus ∙ algebraMap Ainf BdR d) :
    x ∈ d • L.kisinAinf := by sorry

lemma tau_pow_jumpBound_smul_mem_ainfLattice_of_mem_kisinAinf {x : L.Ambient}
    (hx : x ∈ L.kisinAinf) : tau ^ L.jumpBound • x ∈ L.ainfLattice := by sorry

lemma tau_pow_jumpBound_smul_mem_kisinAinf_of_mem_ainfLattice {x : L.Ambient}
    (hx : x ∈ L.ainfLattice) : tau ^ L.jumpBound • x ∈ L.kisinAinf := by sorry

lemma exists_span_eq_kisinModule_linearIndependent :
    ∃ v : Fin (finrank ℤ_[p] L.Carrier) → L.Ambient,
      span k.S (Set.range v) = L.kisinModule ∧
      span Ainf (Set.range v) = L.kisinAinf ∧
      LinearIndependent Ainf v := by sorry

lemma valueFieldPoints_frobKisinAinf_eq_span (l : ℕ) :
    L.valueFieldPoints (L.frobKisinAinf l) =
      span k.S ((fun y : L.Ambient ↦ φ ^ l • y) '' (L.kisinModule : Set L.Ambient)) := by sorry

private lemma mem_kisinAinf_of_mem_kisinModule {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    x ∈ L.kisinAinf := by sorry

private lemma mem_saturateBy_of_mem_kisinAinf {x : L.Ambient} (hx : x ∈ L.kisinAinf) :
    x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice := by sorry

lemma free_kisinModule : Module.Free k.S L.kisinModule := by sorry

lemma saturateBy_tau_span_kisinModule :
    saturateBy (Submonoid.powers tau) (span Ainf (L.kisinModule : Set L.Ambient)) =
      saturateBy (Submonoid.powers tau) L.ainfLattice := by sorry

theorem mem_kisinAinf_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinAinf ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s : BPlus, k.E.val ^ n • μ x = algebraMap BPlus BdR s := by sorry

lemma apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms {μ : L.Functional} {ι : Type} [Fintype ι]
    {v : ι → L.Ambient} (hv_mem : ∀ i : ι, v i ∈ L.kisinModule) {u : ι → Ainf} {n : ℕ}
    (h_val : ∀ ν ∈ L.crysForms, ∃ s ∈ k.bicommutant,
      k.E.val ^ n • ν (∑ i : ι, u i • v i) = algebraMap BPlus BdR s)
    (hμ : μ ∈ L.crysForms) :
    μ (∑ i : ι, (u i - algebraMap k.S Ainf (k.coord₀ (u i))) • v i) = 0 := by sorry

theorem mem_kisinModule_iff_crysForms {x : L.Ambient} :
    x ∈ L.kisinModule ↔ x ∈ saturateBy (Submonoid.powers tau) L.ainfLattice ∧
      ∃ n : ℕ, ∀ μ ∈ L.crysForms, ∃ s ∈ k.bicommutant,
        k.E.val ^ n • μ x = algebraMap BPlus BdR s := by sorry

end New.Lift.KummerChart.JumpLattice

end FrameTheorem

namespace New.Lift.KummerChart.JumpLattice

open Period Submodule FrobGroup

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
  {k : KummerChart Γ} {O : Coeffs} {L : JumpLattice O} {x : L.Ambient} {μ : L.Functional}

lemma pow_smul_gal_sub_mem_span_of_dvd {g : Gp p} {d : BPlus} {m : ℕ} {x : BdR}
    (hd : ∀ {y : BPlus}, y ∈ k.bicommutant → d ∣ g • y - y)
    (hx_mem : ∃ s ∈ k.bicommutant, k.E.val ^ m • x = algebraMap BPlus BdR s) :
    k.E.val ^ (2 * m) • (g • x - x) ∈ BPlus ∙ algebraMap BPlus BdR d := by sorry

lemma conjForm_mem_forms {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hμ : μ ∈ L.forms) : conjForm μ g ∈ L.forms := by sorry

lemma smul_mem_kisinAinf {g : GroupOverGp.G} (hg : ∀ γ ∈ k.subgroup, g * γ * g⁻¹ ∈ k.subgroup)
    (hx : x ∈ L.kisinAinf) : inr g • x ∈ L.kisinAinf := by sorry

end New.Lift.KummerChart.JumpLattice
