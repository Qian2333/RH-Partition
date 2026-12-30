import New.Congruences.Lifting.HodgeExpansion

noncomputable section

namespace New.Lift

open Period KummerChart Topology crysCocycles FrobGroup Submodule Selmer IsLocallyConstant Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] [k : KummerChart Γ] {O : Coeffs}

structure KummerChart.PairingSide (O : Coeffs) extends kerLattice : JumpLattice O where

  paramLattice : GalLattice O Γ

  cocycleMap : paramLattice →ₗ[O] crysCocycles ρ

  zero_mem (i : Letter) : 0 ∈ jumpSet i

section

variable {k} (S S' : PairingSide O)

abbrev KummerChart.PairingSide.extensionLattice : JumpLattice O where
  toGalLattice := ⟨S.Carrier × S.paramLattice.Carrier, extensionRep S.cocycleMap⟩
  jumpSet := S.jumpSet
  embJumps g := insert 0 (S.embJumps g)
  inClass := by
    refine ⟨isAdmissible_extensionRep _ S.inClass.1, fun g u hu ↦ ?_, nofun⟩

    simpa [or_iff_not_imp_left] using fun hu₀ : u ≠ 0 ↦
      S.inClass.2.1 g u (ne_bot_of_le_ne_bot hu (jump_extensionRep_le _ hu₀))
  embJumps_subset h := insert_subset (S.zero_mem _) (S.embJumps_subset h)

abbrev KummerChart.PairingSide.trivialLattice : JumpLattice O where
  toGalLattice := ⟨S.paramLattice, 1⟩
  jumpSet _ := {0}
  embJumps _ := {-0}
  inClass := InClass.of_cyclotomic_pow 0 (by simp)
  embJumps_subset := by simp

abbrev KummerChart.PairingSide.projTrivial : S.extensionLattice.Hom S.trivialLattice :=
  ⟨LinearMap.snd O S.Carrier S.paramLattice.Carrier, fun _ ↦ rfl⟩

abbrev KummerChart.PairingSide.wittFst : S.extensionLattice.Ambient →ₗ[WittCFlat]
  S.kerLattice.Ambient :=
  S.extensionLattice.wittMap S.kerLattice (LinearMap.fst O S.Carrier S.paramLattice.Carrier)

abbrev KummerChart.PairingSide.tensorLattice : JumpLattice O where
  toGalLattice := S.toGalLattice.tensor S'.toGalLattice
  jumpSet i := (S.jumpSet i).image₂ (· + ·) (S'.jumpSet i)
  embJumps g := (S.embJumps g).image₂ (· + ·) (S'.embJumps g)
  inClass := S.inClass.tensor S'.inClass
  embJumps_subset h := by grw [S.embJumps_subset h, S'.embJumps_subset h]

end

variable {k} {S S' : PairingSide O} {e : ℕ} (P : Pairing S.toGalLattice S'.toGalLattice)
  (n : FrobGroup Γ)

abbrev Pairing.tateDualSide : PairingSide O :=
  let T := S.tensorLattice S'
  { toGalLattice := T.toGalLattice.tateDual
    jumpSet i := insert 0 ((T.jumpSet i).image fun u ↦ -u - 1)
    embJumps g := (T.embJumps g).image fun u ↦ -u - 1
    inClass := T.inClass.dual
    embJumps_subset h := by grind [T.embJumps_subset h]
    paramLattice := ⟨O, 1⟩
    cocycleMap := LinearMap.toSpanSingleton O _ P.cocycle
    zero_mem := by simp }

abbrev Pairing.wittPairing :
    DiagTensor (Rep.of (overZp S.ρ)) →ₗ[WittCFlat] DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)) :=
  DiagTensor.pair P.modPairing

def Pairing.IsSafe (e : ℕ) (w : S.extensionLattice.Ambient) (y : S'.extensionLattice.Ambient) :
    Prop :=
  p ^ e • P.wittPairing (S.wittFst w) (S'.wittFst y) ∈ smallPart P.exponent

def Pairing.IsSafeMoveFst (e : ℕ) (y : S.extensionLattice.Ambient)
    (x' : S'.extensionLattice.Ambient) : Prop :=
  ∀ g : k.galMonoid, P.IsSafe e y (g • x' - x')

def Pairing.IsSafeMoveSnd (e : ℕ) (x : S.extensionLattice.Ambient)
    (y' : S'.extensionLattice.Ambient) : Prop :=
  ∀ g : k.galMonoid, P.IsSafe e (g • x - x) (g • y')

structure Pairing.IsSafePath (e : ℕ) (y w x : S.extensionLattice.Ambient)
    (y' w' x' : S'.extensionLattice.Ambient) : Prop where

  isSafeMoveFst_start : P.IsSafeMoveFst e (y - w) y'

  isSafeMoveSnd_start : P.IsSafeMoveSnd e w (y' - w')

  isSafeMoveFst_end : P.IsSafeMoveFst e (w - x) w'

  isSafeMoveSnd_end : P.IsSafeMoveSnd e x (w' - x')

def Pairing.IsScaledCupCoboundary (e : ℕ) (c : S.paramLattice.Carrier)
    (c' : S'.paramLattice.Carrier) : Prop :=
  ∀ ⦃_ : TopologicalSpace Γ⦄, IsOpenEmbedding Γ.overGp.toGp → P.IsCupCoboundary (S.cocycleMap c)
    (p ^ e • S'.cocycleMap c')

lemma wittFst_smul (x : S.extensionLattice.Ambient) :
    S.wittFst (n • x) = n • S.wittFst x + S.trivialLattice.wittMap S.kerLattice
      (LinearMap.fst O.O S.Carrier S.paramLattice.Carrier ∘ₗ extensionRep S.cocycleMap
        (FrobGroup.snd n) ∘ₗ
        LinearMap.inr O.O S.Carrier S.trivialLattice.Carrier) (n • S.projTrivial.wittMap x) := by sorry

lemma Pairing.smul_wittPairing (x : DiagTensor (Rep.of (overZp S.ρ)))
    (y : DiagTensor (Rep.of (overZp S'.ρ))) :
    n • P.wittPairing x y = P.wittPairing (n • x) (n • y) := by sorry

lemma Pairing.isCupCoboundary_of_eq_coboundary [TopologicalSpace Γ]
    (hj : IsOpenEmbedding Γ.overGp.toGp) (a : crysCocycles S.ρ) (a' : crysCocycles S'.ρ)
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ_near : ∀ᶠ h : k.subgroup in 𝓝 1, κ h = 0)
    (h_coboundary : ∀ g h : k.subgroup,
      P.modPairing ((a : Γ → S.Carrier) g) (S'.ρ g ((a' : Γ → S'.Carrier) h)) =
        charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) :
    P.IsCupCoboundary a a' := by sorry

lemma smul_smul_frobGroup_comm {N M : Type} [SMul N M] [SMul (FrobGroup Γ) M]
    [SMulCommClass (FrobGroup Γ) N M] (n : FrobGroup Γ) (a : N) (z : M) : n • a • z = a • n • z := by sorry

lemma eventually_smul_sub_mem_smallPart {m : ℕ}
    (y : DiagTensor (Rep.of (charRep (QuotSpan ((p : ℤ_[p]) ^ m)) χ))) :
    ∀ᶠ g : Γ in nearOne Γ, inr g • y - y ∈ smallPart m := by sorry

lemma Pairing.phi_smul_sub_mem_smallPart {e₁ e₂ : ℕ} {c : S.paramLattice} {c' : S'.paramLattice}
    {x w : S.extensionLattice.Ambient} {x' w' : S'.extensionLattice.Ambient}
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_path : P.IsSafePath e (φ • x) w x (φ • x') w' x')
    (B : S.extensionLattice.Ambient → DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hB : ∀ z : S.extensionLattice.Ambient, B z = p ^ e • P.wittPairing (S.wittFst z))
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hy : B w (S'.wittFst (φ • x' - w')) + B x (S'.wittFst (w' - x')) = φ • y - y)
    (f : FrobGroup Γ → DiagTensor (Rep.of
      (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hf : ∀ n : FrobGroup Γ, f n = B (n • x) (n • S'.wittFst x') -
      n • (B x (S'.wittFst x') - y) - B x (S'.wittFst (n • x' - x')) - y) (g : k.subgroup) :
    φ • f (inr (g : Γ)) - f (inr (g : Γ)) ∈ smallPart P.exponent := by sorry

lemma Pairing.nsmul_modPairing_eq_coboundary {e₁ e₂ e₃ r : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice} {x : S.extensionLattice.Ambient} {x' : S'.extensionLattice.Ambient}
    (hr : p ^ e = p ^ (e₁ + e₂ + e₃) * r)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (B : S.extensionLattice.Ambient → DiagTensor (Rep.of (overZp S'.ρ)) →ₗ[WittCFlat]
      DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hB : ∀ z : S.extensionLattice.Ambient, B z = p ^ e₃ • P.wittPairing (S.wittFst z))
    (y : DiagTensor (Rep.of (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (f : FrobGroup Γ → DiagTensor (Rep.of
      (charRep (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ P.exponent}) χ)))
    (hf : ∀ n : FrobGroup Γ, f n = B (n • x) (n • S'.wittFst x') -
      n • (B x (S'.wittFst x') - y) - B x (S'.wittFst (n • x' - x')) - y)
    (κ : k.subgroup → QuotSpan ((p : ℤ_[p]) ^ P.exponent))
    (hκ : ∀ g : k.subgroup, f (inr (g : Γ)) - DiagTensor.mk 1 (κ g) ∈ smallPart P.exponent)
    (g h : k.subgroup) :
    p ^ e • P.modPairing ((S.cocycleMap c : Γ → S.Carrier) g)
      (S'.ρ g ((S'.cocycleMap c' : Γ → S'.Carrier) h)) =
      r • (charRep (QuotSpan ((p : ℤ_[p]) ^ P.exponent)) χ (g : Γ) (κ h) - κ (g * h) + κ g) := by sorry

lemma Pairing.IsScaledCupCoboundary.of_isSafePath {e₁ e₂ e₃ : ℕ} {c : S.paramLattice}
    {c' : S'.paramLattice}
    (x w : S.extensionLattice.Ambient) (x' w' : S'.extensionLattice.Ambient) (he : e₁ + e₂ + e₃ ≤ e)
    (hx : S.projTrivial.wittMap x = p ^ e₁ • DiagTensor.mk 1 c)
    (hw : S.projTrivial.wittMap w = p ^ e₁ • DiagTensor.mk 1 c)
    (hx' : S'.projTrivial.wittMap x' = p ^ e₂ • DiagTensor.mk 1 c')
    (hw' : S'.projTrivial.wittMap w' = p ^ e₂ • DiagTensor.mk 1 c')
    (h_cocycles : ∀ h : k.galMonoid, P.IsSafeMoveSnd e₃ x (h • x' - x'))
    (h_path : P.IsSafePath e₃ (φ • x) w x (φ • x') w' x') :
    P.IsScaledCupCoboundary e c c' := by sorry

end New.Lift

namespace New.Lift.KummerChart

open Period Submodule FrobGroup Ideal JumpLattice

lemma PairingSide.add_add_padicValNat_factorial_le {p : ℕ} [Fact p.Prime]
    {J d e ω ω' κ a c n : ℕ} (hc_le : c ≤ J * (d * ω' + padicValNat p ω'.factorial))
    (hn_le : (n : ℝ) ≤ a / p ^ J + ω' / (p - 1)) (ha_le : (p - 1) * a ≤ e * (ω + κ))
    (h_ram : 8 * e ≤ p ^ (J + 1))
    (hκ : (2 * J * d * ω' : ℝ) + (2 * J + 4) * ω' / (p - 1) + 8 * e * ω / p ^ (J + 1) ≤ κ) :
    c + n + padicValNat p n.factorial ≤ κ := by sorry

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O : Coeffs}

lemma JumpLattice.tau_pow_smul_mem_ainfLattice_of_eq_chi_pow_smul {L : JumpLattice O} (c : ℕ)
    {x : L.Ambient} {i : Letter} (hx : x ∈ L.withOrders i (stdOrders 0))
    (h_action : ∀ (g : Γ) (t : L.Carrier), L.ρ g t = χ g ^ (c : ℤ) • t) :
    tau ^ c • x ∈ L.ainfLattice := by sorry

lemma JumpLattice.kisinModule_eq_span_of_trivial {L : JumpLattice O}
    (h_triv : ∀ (g : Γ) (t : L.Carrier), L.ρ g t = t) :
    L.kisinModule = Submodule.span k.S (Set.range (DiagTensor.mk 1)) := by sorry

lemma mul_add_pow_mem_of_mul_pow_mem {R : Type*} [CommRing R] {I : Ideal R} {s E q u v : R}
    {n κ : ℕ} (hE : s * E ^ n ∈ I) (hq : q ^ (κ + 1) ∈ I) : s * (u * E + v * q) ^ (n + κ) ∈ I := by sorry

namespace PairingSide

section

variable (S : PairingSide O) (r l : ℕ) (i : Letter)

def constantAt : S.paramLattice →ₗ[ℤ_[p]] S.trivialLattice.Ambient :=
  (S.trivialLattice.letterProj i).restrictScalars ℤ_[p] ∘ₗ
    DiagTensor.mk (ρ := Rep.of (overZp S.trivialLattice.ρ)) 1

def liftIdeal : Ideal Ainf :=
  Ideal.span {↑r} ⊔ (S.extensionLattice.withOrders i (stdOrders l)
    |>.map (S.projTrivial.wittMap.restrictScalars Ainf)
    |>.colon (S.trivialLattice.ainfLattice.map
      ((S.trivialLattice.letterProj i).restrictScalars Ainf)))

def KillsCokernel (κ s : ℕ) : Prop := ↑(p ^ κ * k.E ^ s) ∈ S.liftIdeal 0 0 i

end

lemma mem_liftIdeal_iff {S : PairingSide O} {r l : ℕ} {i : Letter} {s : Ainf} :
    s ∈ S.liftIdeal r l i ↔
    ∃ t : Ainf, ∀ c : S.paramLattice.Carrier, ∃ x ∈ S.extensionLattice.withOrders i (stdOrders l),
      S.projTrivial.wittMap x = (s - r • t) • S.constantAt i c := by sorry

lemma p_pow_mem_liftIdeal_self {S : PairingSide O} {l : ℕ} {i : Letter} {κ : ℕ} :
    (p : Ainf) ^ κ ∈ S.liftIdeal (p ^ κ) l i := by sorry

lemma phi_pow_smul_constantAt {S : PairingSide O} {l : ℕ} {i : Letter}
    (c : S.paramLattice.Carrier) :
    φ ^ l • S.constantAt i c = S.constantAt ((k.letterFrob ^ l) i) c := by sorry

lemma mul_E_pow_mem_liftIdeal_one {S : PairingSide O} {r : ℕ} {i : Letter} {n : ℕ} {s : Ainf}
    (h_mem : s ∈ S.liftIdeal r 0 i) (hn : ∀ u ∈ S.jumpSet i, u ≤ n) :
    s * k.E ^ n ∈ S.liftIdeal r 1 i := by sorry

lemma liftIdeal_le_of_p_pow_mem {S : PairingSide O} {l : ℕ} {i : Letter} {c : ℕ}
    (h_mem : (p : Ainf) ^ c ∈ S.liftIdeal (p ^ (c + 1)) l i) :
    S.liftIdeal (p ^ (c + 1)) l i ≤ S.liftIdeal 0 l i := by sorry

lemma killsCokernel_of_p_pow_mem_liftIdeal {S : PairingSide O} {κ : ℕ} {i : Letter}
    (h_mem : (p : Ainf) ^ κ ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) : S.KillsCokernel i κ 0 := by sorry

lemma constantAt_mem_stdOrdersPart {S : PairingSide O} {l : ℕ} {i : Letter}
    (c : S.paramLattice.Carrier) :
    S.constantAt i c ∈ S.trivialLattice.stdOrdersPart l i := by sorry

lemma phi_pow_smul_mem_liftIdeal_iff {S : PairingSide O} {r : ℕ} {i : Letter} {s : Ainf} (l : ℕ) :
    φ ^ l • s ∈ S.liftIdeal r l ((k.letterFrob ^ l) i) ↔ s ∈ S.liftIdeal r 0 i := by sorry

lemma p_pow_mul_z_pow_mem_liftIdeal_iff {S : PairingSide O} {r : ℕ} {i : Letter} {a c : ℕ} :
    (p : Ainf) ^ c * (k.z : Ainf) ^ (p * a) ∈ S.liftIdeal r 1 (k.letterFrob i) ↔
      (p : Ainf) ^ c * (k.z : Ainf) ^ a ∈ S.liftIdeal r 0 i := by sorry

lemma exists_lift_of_mem_liftIdeal {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    (h_mem : (f : Ainf) ∈ S.liftIdeal r l i) :
    ∃ t : k.S, ∀ y ∈ S.trivialLattice.stdOrdersPart l i, ∃ x ∈ S.extensionLattice.stdOrdersPart l i,
      S.projTrivial.wittMap x = (f - r • t).val • y := by sorry

lemma smul_sub_mem_withOrders_of_stdOrders_one {S : PairingSide O} {i : Letter}
    {x : S.extensionLattice.Ambient} (hx_loc : x ∈ S.extensionLattice.kisinLoc)
    (hx_exp : x ∈ S.extensionLattice.withOrders i (stdOrders 1)) (g : k.galMonoid) :
    g • x - x ∈ S.extensionLattice.withOrders i fun (a : ℕ) (u : ℤ) ↦ if a < 1 then 1 else -u := by sorry

lemma stdOrders_one_le_add (a : ℕ) (u : ℤ) :
    stdOrders 1 a u ≤ (if a < 1 then 1 else -u) + if 0 = a then -1 else 0 := by sorry

lemma mem_liftIdeal_of_mul_eq_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    {d s : Ainf} (α : Ainf) (g : k.galMonoid) (hd : IsSMulRegular S.trivialLattice.Ambient d)
    (h_dvd : ∀ t : k.S, d ∣ g • t - t)
    (h_div_orders : ∀ x ∈ S.extensionLattice.stdOrdersPart l i,
      ∃ y ∈ S.extensionLattice.withOrders i (stdOrders l), d • y = g • x - x)
    (hf : (f : Ainf) ∈ S.liftIdeal r l i) (h_eq : d * s = α * (g • f - f)) :
    s ∈ S.liftIdeal r l i := by sorry

lemma mem_liftIdeal_of_eq_zTau_mul_smul_sub {S : PairingSide O} {r l : ℕ} {i : Letter} {f : k.S}
    {s : Ainf} (α β : Ainf) (g : k.galMonoid) (hf : (f : Ainf) ∈ S.liftIdeal r l i)
    (h_eq : k.zTau * (s + β * f) = α * (g • f - f)) :
    s ∈ S.liftIdeal r l i := by sorry

lemma mem_liftIdeal_of_eq_mul_smul_sub {S : PairingSide O} {r : ℕ} {i : Letter} {f : k.S} {s : Ainf}
    (α β : Ainf) (g : k.galMonoid) (hf : (f : Ainf) ∈ S.liftIdeal r 1 i)
    (h_eq : k.zTau * k.E * (s + β * f) = α * (g • f - f)) :
    s ∈ S.liftIdeal r 1 i := by sorry

lemma mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob {S : PairingSide O} {r : ℕ} {i : Letter}
    {a n : ℕ} (c κ : ℕ) (h_exponent : p * a ≤ n)
    (h_mem : ((p ^ c * k.z ^ n : k.S) : Ainf) ∈ S.liftIdeal r 1 (k.letterFrob i))
    (h_cost : c + padicValNat p n.factorial ≤ κ + padicValNat p (p * a).factorial) :
    (p : Ainf) ^ κ * (k.z : Ainf) ^ a ∈ S.liftIdeal r 0 i := by sorry

lemma mem_liftIdeal_of_mul_E_pow {S : PairingSide O} {r : ℕ} {i : Letter} {a c n κ b : ℕ}
    (h_mem : ((p ^ c * k.z ^ a * k.E ^ n : k.S) : Ainf) ∈ S.liftIdeal r 1 i)
    (h_cost : c + k.differentBound * n + padicValNat p n.factorial ≤ b) (h_exponent : a + n ≤ κ) :
    (p : Ainf) ^ b * (k.z : Ainf) ^ κ ∈ S.liftIdeal r 1 i := by sorry

lemma p_pow_mul_z_pow_pred_mem_liftIdeal {S : PairingSide O} {r c n : ℕ} {i : Letter}
    (hn_pos : 1 ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i) :
    (p : Ainf) ^ (c + padicValNat p n + 1) * k.z.val ^ (n - 1) ∈ S.liftIdeal r 0 i := by sorry

lemma p_pow_mul_z_pow_mem_liftIdeal_of_le {S : PairingSide O} {r c κ m n : ℕ} {i : Letter}
    (h_exponent : m ≤ n) (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i)
    (h_cost : c + n + padicValNat p n.factorial ≤ κ + m + padicValNat p m.factorial) :
    (p : Ainf) ^ κ * k.z.val ^ m ∈ S.liftIdeal r 0 i := by sorry

lemma p_pow_mul_z_pow_div_mem_liftIdeal {S : PairingSide O} {r c n ω : ℕ} {j : Letter}
    (h_wt : ∀ u ∈ S.jumpSet (k.letterFrob j), u ≤ ω)
    (h_mem : (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 (k.letterFrob j)) :
    (p : Ainf) ^ (c + k.differentBound * ω + padicValNat p ω.factorial) * k.z.val ^ ((n + ω) / p)
      ∈ S.liftIdeal r 0 j := by sorry

lemma exists_forall_z_pow_mem_liftIdeal (S : PairingSide O) (κ : ℕ) :
    ∃ a : ℕ, ∀ i : Letter, k.z.val ^ a ∈ S.liftIdeal (p ^ κ) 0 i := by sorry

lemma exists_z_pow_mem_liftIdeal {S : PairingSide O} {ω : ℕ}
    (h_jumps : ∀ i : Letter, ∀ u ∈ S.jumpSet i, u ≤ ω) (κ : ℕ) :
    ∃ a : ℕ, (∀ i : Letter, k.z.val ^ a ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) ∧
      (p - 1) * a ≤ k.e * (ω + κ) := by sorry

lemma killsCokernel_zero_zero_of_small_jumps {S : PairingSide O} {ω : ℕ}
    (h_wt : ∀ i : Letter, ∀ u ∈ S.jumpSet i, u ≤ ω) (h_small : k.e * ω ≤ p - 2) (i : Letter) :
    S.KillsCokernel i 0 0 := by sorry

lemma killsCokernel_of_isUnramified {S : PairingSide O} {i : Letter} (s t : ℕ)
    (h_jumps : ∀ j : Letter, ∀ u ∈ S.jumpSet j, u ≤ ↑((p - 3) * (s + t))) (h_unram : k.IsUnramified)
    (hp : 5 ≤ p) : S.KillsCokernel i s t := by sorry

lemma exists_p_pow_mul_z_pow_mem_liftIdeal_and_le {S : PairingSide O} {r a ω J : ℕ}
    (ha_mem : ∀ j : Letter, k.z.val ^ a ∈ S.liftIdeal r 0 j) {i : Letter}
    (h_next : ∀ t ∈ Finset.Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ ω) :
    ∃ c n : ℕ, (p : Ainf) ^ c * k.z.val ^ n ∈ S.liftIdeal r 0 i ∧
      c ≤ J * (k.differentBound * ω + padicValNat p ω.factorial) ∧
      (n : ℝ) ≤ a / p ^ J + ω / (p - 1) := by sorry

lemma killsCokernel_zero_of_jumps_le {S : PairingSide O} {ω ω' J κ : ℕ} {i : Letter}
    (h_jumps : ∀ j : Letter, ∀ u ∈ S.jumpSet j, u ≤ ω)
    (h_next : ∀ t ∈ Finset.Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ ω')
    (h_ram : 8 * k.e ≤ p ^ (J + 1))
    (hκ : (2 * J * k.differentBound * ω' : ℝ) + (2 * J + 4) * ω' / (p - 1) +
      8 * k.e * ω / p ^ (J + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by sorry

end PairingSide

end New.Lift.KummerChart

end
