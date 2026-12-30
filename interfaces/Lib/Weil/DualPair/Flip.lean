import Lib.Weil.DualPair.KernelLaws

noncomputable section

namespace New

section Flip

open NumberField Matrix WeilData Fock stdLattice Fintype CoordChange G Int Weil MvPolynomial

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
  {s : n → ℤˣ} {t t' : a → ℤˣ} {c : (Ô E)ˣ} (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
  (V : Space E a t) (W : Space E n s) (V' : Space E a t')

@[simps! -isSimp val]
def flipIdele (c : (Ô E)ˣ) (t : ℤˣ) : (𝔸 E)ˣ :=
  MulEquiv.prodUnits.symm (t.map (castRingHom (InfinitePlace E → ℂ)).1, c.map (Ô E).subtype * α *
    star α⁻¹)

def flipCoords : CoordChange E (.id ℂ) (homSigns t s) (homSigns s t') where
  φ := starCoordEquiv (.prodComm ..) (flipIdele c ∘ homSigns t s)
  realEquiv :=
    starCoordEquiv (.prodCongr 1 (.prodComm ..)) fun i ↦ .map (castRingHom ℂ) (homSigns t s i.2)
  finEquiv := starCoordEquiv (.prodComm ..) fun _ ↦ c.map (Ô E).subtype
  apply_adelicSum := by

    simp [adelicSum, val_scaleIdele_fst, val_scaleIdele_snd, ← mul_assoc, mul_comm,
      starCoordEquiv, val_flipIdele, _root_.funext_iff, Prod.ext_iff]
    grind [star_mul', star_one, α.mul_inv]
  beta_realEquiv := by

    simp [ht, realHeisenberg, signMatrix, dotProduct, Finset.sum_comm (γ := a), ← mul_assoc,
      ← cast_mul,
      mul_comm, pairSign, mulVec_diagonal, sum_prod_type, starCoordEquiv]
    grind
  vac_realEquiv := by
    simp [dotProduct, Finset.sum_comm (γ := a), ← mul_assoc, ← cast_mul, mul_comm, realVac,
      starCoordEquiv, sum_prod_type]
  selfDualAddChar_finEquiv := by

    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, ← selfDualAddChar_star, star_half, starCoordEquiv, sum_prod_type]
  dot_finEquiv := by
    simp_all [dotProduct, Finset.sum_comm (γ := a), mul_right_comm _ _ (star c.1.1), ← mul_assoc,
      mul_comm, starCoordEquiv, sum_prod_type]
  finEquiv_mem x := by

    erw [Submodule.smul_mem_iff' _ c]
    simp [intVectors, stdLattice]
    grind [star_star, star_mem_Ô]

lemma flipCoords_apply (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t) (x : a × n → 𝔸 E) :
    (flipCoords (s := s) hc ht).φ x =
      matrixToVec ((flipIdele c 1).1 • (stdForm E s * (vecToMatrix x)ᴴ * stdForm E t)) := by sorry

lemma flipCoords_map_omega (hc : star (c : 𝔸f E) * c = -1) (V : Space E a t) (W : Space E n s)
    {V' : Space E a (-t)} (g : G E t) (h : G E s) (f : 𝒮 (V.hom W)) :
    (flipCoords hc rfl).map ((V.hom W).ω (onHom (g, h)) f) =
      pairChar (upsilonU1 ^ card n) (upsilonU1 ^ card a) (h, g) •
        (W.hom V').ω (onHom (h, G.neg g)) ((flipCoords hc rfl).map f) := by sorry

@[simps -isSimp]
def Seesaw.flipSpace : Space E a (-t) where
  J := -V.J
  x := .scalar a (star (flipIdele normNegOne 1)) * V.x
  gram_point := by

    simp [Matrix.map_neg, V.gram_point, stdForm, ← smul_eq_diagonal_mul, ← diagonal_smul,
      val_flipIdele, Prod.ext_iff, _root_.funext_iff]
    grind [star_normNegOne_mul_self, star_mul, star_one, α.mul_inv]

lemma flipCoords_map_pairWeil (hc : star (c : 𝔸f E) * c = -1) (V : Space E a t) (W : Space E n s)
    (V' : Space E a (-t)) (a' b : AutChar E) (g : G E t) (h : G E s) (f : 𝒮 (V.hom W)) :
    (flipCoords hc rfl).map (pairWeil V W a' b (g, h) f) =
      pairWeil W V' (b⁻¹ * upsilonU1 ^ card n) (a'⁻¹ * upsilonU1 ^ card a) (h, G.neg g)
        ((flipCoords hc rfl).map f) := by sorry

lemma exists_theta_flipCoords_map_eq_mul
    (hV' : (V'.x : Matrix a a (𝔸 E)) = star (flipIdele c 1 : 𝔸 E) • V.x) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ f : 𝒮 (V.hom W), (W.hom V').θ ((flipCoords hc ht).map f) = z * (V.hom W).θ f := by sorry

lemma flipCoords_map_schrodingerOp {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (Ψ : (n × a → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat A Ψ] :
    (flipCoords hc ht).map ((V.hom W).schrodingerOp A Ψ (V.hom W).vacElem) =
      (W.hom V').schrodingerOp (star ⁻¹' A)
        (fun y : a × n → 𝔸f E ↦ Ψ (matrixToVec ((c : 𝔸f E) • (vecToMatrix y)ᴴ)))
          (W.hom V').vacElem := by sorry

lemma exists_pairTheta_flip (l : G E t')
    (hl : (V'.x : Matrix a a (𝔸 E)) * l.adeleMatrix = star (flipIdele c 1 : 𝔸 E) • V.x)
      (b : AutChar E) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ (a' : AutChar E) (f : 𝒮 (V.hom W)) (g : G E t) (h : G E s) (g' : G E t'),
        g'.adeleMatrix = l.adeleMatrix * g.adeleMatrix →
        pairTheta W V' (b⁻¹ * upsilonU1 ^ card n) (a'⁻¹ * upsilonU1 ^ card a)
            ((flipCoords hc ht).map f) (h, g') =
          z * pairTheta V W a' b f (g, h) := by sorry

def flipPoly (t : a → ℤˣ) (s : n → ℤˣ) :
    MvPolynomial (InfinitePlace E × n × a) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × a × n) ℂ :=
  bind₁ fun p : InfinitePlace E × n × a ↦ (homSigns (-t) s p.2 : ℂ) • X (R := ℂ) (p.1, p.2.swap)

lemma realMap_flipCoords_polyVector (hc : star (c : 𝔸f E) * c = -1) (ht : t' = -t)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    (flipCoords (s := s) hc ht).realMap (polyVector (realSigns E (homSigns t s)) P) =
      polyVector (realSigns E (homSigns s t')) (flipPoly t' s P) := by sorry

end Flip

section KernelFlip

open NumberField Matrix ComplexConjugate WeilData Space Fintype G Gf CoordChange Weil Exchange

variable {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E]
  (𝔪 : Modulus E) (S : Space E n s) (T : Space E m t)

noncomputable def Modulus.flipScalar (n := Unit) [Fintype n] [DecidableEq n] : Gf E n :=
  scalarFin n (divStar (star (𝔪.generator * α)))

private def Modulus.vacTranslate {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℤˣ}
    (X : Space E ι r) (w : ι → Ô E) : 𝒮 X :=
  X.ϱ (finVec (idem 𝔪.places • -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ w)) X.vacElem

private lemma Modulus.vacTranslate_eq_schrodingerOp_boxIndicator {ι : Type} [Fintype ι]
    [DecidableEq ι] {r : ι → ℤˣ} (X : Space E ι r) (w : ι → Ô E) :
    𝔪.vacTranslate X w =
      X.schrodingerOp 𝔪.places
        (fun x : ι → 𝔸f E ↦
          boxIndicator ι 𝔪.places (x + -(↑𝔪.generator⁻¹ : 𝔸f E) • Subtype.val ∘ w))
        X.vacElem := by sorry

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (𝔪 : Modulus E) in

lemma Modulus.finIdeleAbs_generator :
    finIdeleAbs 𝔪.generator = (card 𝔪.ResidueRing : ℝ)⁻¹ := by sorry

private lemma Modulus.exists_pairWeil_vacTranslate (V : Space E m (-t)) (a b : AutChar E) :
    ∃ C : ℂ, ‖C‖ ^ 2 = card 𝔪.ResidueRing ^ (card m * card n) ∧ ∀ w : n × m → Ô E,
      pairWeil V S a b ((1, scalarFin m (divStar (star 𝔪.generator))), 1, 1)
          (𝔪.vacTranslate (V.hom S) w) =
        C • (V.hom S).schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single (𝔪.reduction ∘ w) 1))
          (V.hom S).vacElem := by sorry

private lemma Modulus.flipCoords_map_vacTranslate {c : (Ô E)ˣ}
    (hc_neg : star ((-c : (Ô E)ˣ) : 𝔸f E) * ((-c : (Ô E)ˣ) : 𝔸f E) = -1) (V : Space E m (-t))
    (v : Matrix n m (Ô E)) :
    (flipCoords (s := s) hc_neg (neg_neg t).symm).map (𝔪.vacTranslate (V.hom S) (matrixToVec v)) =
      (S.hom T).schrodingerOp 𝔪.places
        (𝔪.liftFn ((fun ρ : Matrix m n 𝔪.ResidueRing ↦
          𝔪.primAddChar.mulShift (𝔪.reduction (-star c))
          (ρ * of fun (i : n) (j : m) ↦ 𝔪.reduction (v i j)).trace) ∘ vecToMatrix))
        (S.hom T).vacElem := by sorry

lemma Modulus.exists_modKernel_flip (c : (Ô E)ˣ) (hc : star (c : 𝔸f E) * c = -1)
    (V : Space E m (-t)) (hV : ((1, c) : 𝔸 E) • (T.x : Matrix m m (𝔸 E)) = V.x) (a b : AutChar E) :
    ∃ C : ℂ,
      ‖C‖ ^ 2 * card 𝔪.ResidueRing ^ (card m * card n) = 1 ∧
      ∀ (D : Matrix n m 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × n × m) ℂ)
        (g : G E t) (h : G E s),
        modKernel V S a b 𝔪 D P (G.neg g) h =
          C * modKernel S T (b⁻¹ * upsilonU1 ^ card n) (a⁻¹ * upsilonU1 ^ card m) 𝔪
            (matrixFourier (𝔪.primAddChar.mulShift (𝔪.reduction (-star c))) D) (flipPoly t s P) h
            (g * (1, 𝔪.flipScalar m)) := by sorry

lemma Exchange.exists_conj_modKernel_eq_swap (a b : AutChar E) :
    ∃ c : ℂ,
      ‖c‖ ^ 2 * card 𝔪.ResidueRing ^ (card n * card m) = 1 ∧
      ∀ (D : Matrix m n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × m × n) ℂ)
        (g : G E s) (h : G E t),
        conj (modKernel S T a b 𝔪 D P g h) =
          c * modKernel T S b a 𝔪
            (matrixFourier 𝔪.primAddChar fun v : Matrix m n 𝔪.ResidueRing ↦ conj (D v))
            (flipPoly s t (P.map conj)) h (g * 𝔪.flipScalar n) := by sorry

lemma exists_modKernel_flip_line (ε : ℤˣ) (𝔪 : Modulus E) (b a' : AutChar E) (k : Gf E Unit) :
    ∃ ψ : AddChar 𝔪.ResidueRing ℂ, ∃ c : ℂˣ,
      ‖(c : ℂ)‖ ^ 2 * card (n → 𝔪.ResidueRing) = 1 ∧
      ∀ (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) (D : Matrix n Unit 𝔪.ResidueRing → ℂ)
        (h : G E s),
        modKernel (signedSpace E fun _ : Unit ↦ -ε) S 1 b 𝔪 D P (1, k) h =
          c * modKernel S (signedSpace E fun _ : Unit ↦ ε) a' upsilonU1 𝔪 (matrixFourier ψ D)
            (flipPoly (fun _ : Unit ↦ ε) s P) h (1, k * 𝔪.flipScalar Unit) := by sorry

end KernelFlip

end New

end
