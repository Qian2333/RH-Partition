import New.Congruences.Lifting.CupProductBound

namespace New.Lift

section TameKiller

open KummerChart JumpLattice Period WittVector Submodule FrobGroup Module Finset Polynomial
  LinearMap PairingSide algebraMap

class TameChart {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p)) extends
    KummerChart Γ where

  tameMultiplier : WittFq f

  tameGen : Γ

  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) e

  tameGen_pow_smul_z (k : ℕ) : toGp (tameGen ^ k) • chart.z.val = ↑(tameMultiplier ^ k) * chart.z

  isWeilPair_tameGen : IsWeilPair (toGp tameGen) 0

  fixesLambda_tameGen_pow (k : ℕ) : FixesLambda f (toGp (tameGen ^ k))

  ϖ : PadicAlgCl p

  apply_varpi (g : subgroup) : toGp g.val ϖ = ϖ

  varpi_pow_eq : ϖ ^ e = p

  tame : ¬p ∣ e

  [normal : subgroup.Normal]

namespace TameChart

open scoped TensorProduct

lemma conjForm_mem_crysForms {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {d : TameChart Γ}
    {O : d.Coeffs} {L : d.JumpLattice O}
    {μ : L.Functional} (hμ : μ ∈ L.crysForms) (g : Γ) : conjForm μ g ∈ L.crysForms := by sorry

lemma sum_coeff_smul_conjForm_apply_eq_zero {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {μ : L.Functional} (hμ_crys : μ ∈ L.crysForms)
    {x : L.Ambient} (hx_mem : x ∈ L.kisinAinf) :
    ∑ k ∈ range (q.natDegree + 1), q.coeff k • conjForm μ (d.tameGen ^ k) x = 0 := by sorry

lemma exists_z_smul_eq_sum_tameGen {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {d : TameChart Γ}
    {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf,
      d.z.val • y =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • FrobGroup.inr (d.tameGen ^ k) • x := by sorry

lemma aeval_linearFrob_extensionLattice_eq_zero {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O))) :
    aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) (q * (X - 1)) = 0 := by sorry

lemma count_constantCoeff_aeval_tameMultiplier_pow_le {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {Q : ℤ_[p][X]}
    (hQ : Q.Monic) {ν : ℕ} (hν : ν ≤ d.e)
    [DecidablePred fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0] :
    ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0) ≤ Q.natDegree := by sorry

lemma aeval_tameMultiplier_pow_mul_mem_liftIdeal {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {Q : ℤ_[p][X]} {S : d.PairingSide O}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0) (hQ_one : Q.eval 1 = 0)
    {r t k : ℕ} {i : d.Letter} (h_mem : p ^ t * d.z.val ^ (k + 1) ∈ S.liftIdeal r 0 i) :
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) ∈
      S.liftIdeal r 0 i := by sorry

lemma killsCokernel_of_isKilledBy {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {n m : ℕ} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O)))
    (h_jumps : ∀ i : d.Letter, ∀ u ∈ S.jumpSet i, u ≤ n) (hq_monic : q.Monic)
    (he_le : d.e ≤ p ^ m) {κ : ℕ} {i : d.Letter} (h_small : n + κ + 2 < p)
    (h_cost : m * (q.natDegree + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by sorry

end TameChart

end TameKiller

section TameChartExists

open Period WittVector Selmer NeZero Function PadicComplex QuotientGroup

lemma exists_normal_fixer_index_coprime {p e : ℕ} [hp : ThePrime p] {f : ℕ+} (hf : ¬p ∣ f)
    (he : e ∣ p ^ f.val - 1) {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) :
    ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p := by sorry

lemma exists_chart_untilt_varpiFlat_eq {p e : ℕ} [ThePrime p] (f : ℕ+) {ϖ : OC} (hϖ : ϖ ^ e = p) :
    ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ := by sorry

lemma exists_inertia_smul_z_eq_teichmuller {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {x : OFlat}
    (hx_untilt_pow : x.untilt ^ c.e = p) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p), s • c.z.val = teichmuller p x := by sorry

lemma fixesLambda_of_mem_inertiaGroup {p : ℕ} [ThePrime p] (f : ℕ+) {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) : FixesLambda f g := by sorry

lemma exists_inertia_smul_z_eq_teichmuller_mul {p : ℕ} [ThePrime p] (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {a : flatFq c.f} (ha : a ^ c.e = 1) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p),
      s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val := by sorry

lemma pow_smul_z_eq_pow_mul {p : ℕ} [ThePrime p] {c : Chart} {g : Gp p} {ξ : WittFq c.f}
    (hg : FixesLambda c.f g) (hz : g • c.z.val = algebraMap (WittFq c.f) Ainf ξ * c.z.val)
    (n : ℕ) : g ^ n • c.z.val = algebraMap (WittFq c.f) Ainf (ξ ^ n) * c.z.val := by sorry

lemma exists_coe_eq_of_pow_eq_p {p e : ℕ} [ThePrime p] (he : e ≠ 0) {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p := by sorry

lemma exists_tameChart {p e : ℕ} [hp : ThePrime p] [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) :
    ∃ d : TameChart Γ, d.e = e := by sorry

end TameChartExists

end New.Lift
