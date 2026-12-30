import Lib.Adelic.AutomorphicForms.Basic
import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Lib.Adelic.Witt.IwasawaDecomposition
import Lib.Weil.Fock.OscillatorPair
import Lib.Weil.MixedModel.ThetaInvariance
import Lib.Weil.Periods.Grading

noncomputable section

namespace New

section PairBasic

open Fintype Matrix Prod Kronecker RingHom Space G

variable {E m m' l l' R : Type*} [Field E] [CMType E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  (p : G E s × G E s') (g : G E s)

@[simp]
lemma vecToMatrix_matrixToVec (x : Matrix m' m R) : vecToMatrix (matrixToVec x) = x := by sorry

@[simp]
lemma matrixToVec_vecToMatrix (y : m' × m → R) : matrixToVec (vecToMatrix y) = y := by sorry

@[simp]
lemma matrixToVec_add [Add R] (x y : Matrix m' m R) :
  matrixToVec (x + y) = matrixToVec x + matrixToVec y := by sorry

@[simp]
lemma matrixToVec_zero [Zero R] : matrixToVec (0 : Matrix m' m R) = 0 := by sorry

@[simp]
lemma matrixToVec_smul {M : Type*} [SMul M R] (c : M) (x : Matrix m' m R) :
    matrixToVec (c • x) = c • matrixToVec x := by sorry

@[simp]
lemma star_matrixToVec_dotProduct_matrixToVec [Semiring R] [StarRing R] [Fintype m] [Fintype m']
    (x y : Matrix m' m R) :
    star (matrixToVec x) ⬝ᵥ matrixToVec y = trace (xᴴ * y) := by sorry

private lemma matrixToVec_eq_vec_transpose (M : Matrix m' m R) : matrixToVec M = vec Mᵀ := by sorry

@[local simp]
lemma kronecker_mulVec_eq_matrixToVec [CommSemiring R] [Fintype m] [Fintype m'] (A : Matrix l' m' R)
    (B : Matrix m l R) (x : m' × m → R) :
    A ⊗ₖ Bᵀ *ᵥ x = matrixToVec (A * vecToMatrix x * B) := by sorry

section

section

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E] (p : G E s × G E s')
  (g : G E s)

@[simp]
lemma G.adeleMatrix_onHom : (onHom p).adeleMatrix = p.2.adeleMatrix ⊗ₖ p.1⁻¹.adeleMatrixᵀ := by sorry

lemma G.onHom_mulVec (x : n' × n → 𝔸 E) :
    (onHom p).adeleMatrix *ᵥ x =
      matrixToVec (p.2.adeleMatrix * vecToMatrix x * p.1⁻¹.adeleMatrix) := by sorry

@[fun_prop]
lemma G.continuous_onHom : Continuous (onHom : G E s × G E s' → G E (homSigns s s')) := by sorry

lemma G.onHom_eq :
    onHom p = (fun w : NumberField.InfinitePlace E ↦ Fock.pairHom s' s (p.1.1 w, p.2.1 w),
      U.kroneckerHom (one_mul 1) (by simp) (p.1.2, p.2.2)) := by sorry

lemma G.onHom_snd :
    ((onHom p).2 : Matrix (n' × n) (n' × n) (𝔸f E)) =
      (p.2.2 : Matrix n' n' (𝔸f E)) ⊗ₖ ((p.1.2⁻¹ : Gf E n) : Matrix n n (𝔸f E))ᵀ := by sorry

@[simp]
lemma G.coe_det : g.det.val = g.adeleMatrix.det := by sorry

lemma G.onHom_fin (g : Gf E n) (h : Gf E n') :
    let k : G E (homSigns s s') := onHom ((1, g), 1, h)
    k = (1, k.2) := by sorry

@[simp↓]
lemma G.det_snd : (g.det : 𝔸 E).2 = (g.2 : Matrix n n (𝔸f E)).det := by sorry

@[fun_prop]
lemma G.continuous_det : Continuous (det : G E s → unitary (𝔸 E)) := by sorry

lemma G.det_onHom : (onHom p).det = p.2.det ^ card n * p.1.det⁻¹ ^ card n' := by sorry

@[simp↓]
lemma det_fst : (g.det : 𝔸 E).1 =
    fun w : NumberField.InfinitePlace E ↦ ((g.1 w : GL n ℂ) : Matrix n n ℂ).det := by sorry

@[simp↓]
lemma det_atPlace (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    g.det.val.2 w = (g.2.atPlace w).val.det := by sorry

end

end

lemma Space.vecAtPoint_hom (x : Matrix n' n E) :
    (S.hom T).vecAtPoint (matrixToVec x) = matrixToVec (T.ratMap S x) := by sorry

lemma G.onHom_mem_Gamma {g : G E s} {h : G E s'} (hg : g ∈ S.Γ) (hh : h ∈ T.Γ) :
    onHom (g, h) ∈ (S.hom T).Γ := by sorry

@[simp]
lemma pairChar_apply : pairChar a b p = a.val p.2.det * (b.val p.1.det : ℂ)⁻¹ := by sorry

@[simp]
lemma AutChar.apply_det_ratEmbed (γ : U S.J) : a.val (S.ratEmbed γ).det = 1 := by sorry

variable [WeilData E]

@[local simp]
lemma pairWeil_apply (f : 𝒮 (S.hom T)) :
    pairWeil S T a b p f = pairChar a b p • ω (S.hom T) (G.onHom p) f := by sorry

@[fun_prop]
lemma continuous_pairWeil :
    Continuous fun q : (G E s × G E s') × 𝒮 (S.hom T) ↦ pairWeil S T a b q.1 q.2 := by sorry

@[simp]
lemma dataInner_pairWeil (f f' : 𝒮 (S.hom T)) :
    dataInner (S.hom T) (pairWeil S T a b p f) (pairWeil S T a b p f') =
      dataInner (S.hom T) f f' := by sorry

lemma pairWeil_of_mem_Gamma {g : G E s} {h : G E s'} (hg : g ∈ S.Γ) (hh : h ∈ T.Γ)
    (f : 𝒮 (S.hom T)) (x : n' × n → 𝔸 E) :
    pairWeil S T a b (g, h) f x = f (h⁻¹.adeleMatrix ⊗ₖ g.adeleMatrixᵀ *ᵥ x) := by sorry

lemma pairTheta_mul (f : 𝒮 (S.hom T)) (p q : G E s × G E s') :
    pairTheta S T a b f (p * q) = pairTheta S T a b (pairWeil S T a b q f) p := by sorry

@[fun_prop]
lemma continuous_pairTheta : Continuous ↿(pairTheta S T a b) := by sorry

end PairBasic

section PairReal

section

variable {E : Type} [Field E] [NumberField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (γ γ' : NumberField.InfinitePlace E → ℤ)

open Matrix Kronecker
  Fock Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

abbrev PairFock (E : Type) [Field E] [NumberField E] {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] (s : n → ℤˣ) (s' : n' → ℤˣ) : Type :=
  fockSpace (realSigns E (homSigns s s'))

def pairHomInf :
    GInf E s × GInf E s' →*
      USign fun (p : NumberField.InfinitePlace E × n' × n) ↦ homSigns s s' p.2 :=
  blockU.comp
    (MonoidHom.pi fun w ↦
      (pairHom s' s).comp ((Pi.evalMonoidHom _ w).prodMap (Pi.evalMonoidHom _ w)) :
      GInf E s × GInf E s' →* GInf E (homSigns s s'))

@[simps! -isSimp apply_apply]
def realPairWeil : GInf E s × GInf E s' →* PairFock E s s' →L[ℂ] PairFock E s s' where
  toFun p :=
    (∏ w : NumberField.InfinitePlace E, (p.2 w).1.1.det ^ γ w * (p.1 w).1.1.det ^ (-γ' w)) •
      realWeil (pairHomInf p)
  map_one' := by simp
  map_mul' p q := by
    simp [mul_zpow, prod_mul_distrib]
    module

@[fun_prop]
lemma continuous_realPairWeil :
    Continuous fun q : (GInf E s × GInf E s') × PairFock E s s' ↦ realPairWeil γ γ' q.1 q.2 := by sorry

private lemma principalMinor_eq_det_toSquareBlock {ι : Type} [Fintype ι] [DecidableEq ι]
    (y : Matrix ι ι ℂ) (ε : ι → ℤˣ) (σ : ℤˣ) :
    principalMinor y (ε · = σ) = (y.toSquareBlock ε σ).det := by sorry

lemma det_eq_prod_principalMinor {u : USign s}
    (hu : (u : Matrix n n ℂ) ∈ blockDiagAlg s) :
    (u : Matrix n n ℂ).det = ∏ σ : ℤˣ, principalMinor u (s · = σ) := by sorry

lemma Fock.realMultiplier_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) :
    realMultiplier u = (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ := by sorry

lemma Fock.realVac_mulVec_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) (y : ι → ℂ) :
    realVac ((u : Matrix ι ι ℂ) *ᵥ y) = realVac y := by sorry

lemma vacuumFn_mulVec_of_mem_maxCompact {E : Type} [Field E] [CMType E]
    [WeilData E] {k : G E s} (hk : k ∈ maxCompact E s) (x : n → 𝔸 E) :
    vacuumFn (k.adeleMatrix *ᵥ x) = vacuumFn x := by sorry

lemma weilMultiplier_mul_of_mem_maxCompact {E : Type} [Field E] [CMType E] [WeilData E]
    {k k' : G E s} (hk : k ∈ maxCompact E s) (g : G E s) (hk' : k' ∈ maxCompact E s) :
    weilMultiplier (k * g * k') = weilMultiplier k * weilMultiplier g * weilMultiplier k' := by sorry

lemma Space.dataInner_omega_of_mem_maxCompact {E : Type} [Field E] [CMType E] [WeilData E]
    (V : Space E n s) {k : G E s} (hk : k ∈ maxCompact E s) (f : 𝒮 V) (x : n → 𝔸 E) :
    V.dataInner (V.ϱ x V.vacElem) (V.ω k f) =
      weilMultiplier k * V.dataInner (V.ϱ (k⁻¹.adeleMatrix *ᵥ x) V.vacElem) f := by sorry

lemma Fock.realWeil_polyVector_of_mem_blockDiagAlg {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {u : USign ε} (hu : (u : Matrix ι ι ℂ) ∈ blockDiagAlg ε) (P : MvPolynomial ι ℂ) :
    realWeil u (polyVector ε P) =
      (principalMinor (u : Matrix ι ι ℂ) fun i : ι ↦ ε i = -1)⁻¹ •
        polyVector ε (aeval (fun i : ι ↦ ∑ j : ι,
          (if ε i = 1 then (u : Matrix ι ι ℂ) j i else (↑u⁻¹ : Matrix ι ι ℂ) i j) • X j) P) := by sorry

private lemma kronecker_mem_blockDiagAlg {A : Matrix n' n' ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ blockDiagAlg s') (hB : B ∈ blockDiagAlg s) :
    A ⊗ₖ B ∈ blockDiagAlg (homSigns s s') := by sorry

lemma realPairWeil_polyVector {x : GInf E s} {y : GInf E s'}
    (hx : ∀ w : NumberField.InfinitePlace E, (x w : Matrix n n ℂ) ∈ blockDiagAlg s)
    (hy : ∀ w : NumberField.InfinitePlace E, (y w : Matrix n' n' ℂ) ∈ blockDiagAlg s')
    (P : MvPolynomial (NumberField.InfinitePlace E × n' × n) ℂ) :
    realPairWeil γ γ' (x, y) (polyVector (realSigns E (homSigns s s')) P) =

      (∏ w : NumberField.InfinitePlace E, ∏ σ ∈ ({1, -1} : Finset ℤˣ),
        principalMinor (y w) (s' · = σ) ^ (γ w - Nat.card {i : n // s i = -σ}) *
          principalMinor (x w) (s · = σ) ^ (Nat.card {i : n' // s' i = -σ} - γ' w)) •

      polyVector (realSigns E (homSigns s s'))
        (aeval (fun ((w, a, b) : NumberField.InfinitePlace E × n' × n) ↦ ∑ i : n', ∑ j : n,
          (if s' a = s b then (y w : Matrix n' n' ℂ) i a * (↑(x w)⁻¹ : Matrix n n ℂ) b j
            else (↑(y w)⁻¹ : Matrix n' n' ℂ) a i * (x w : Matrix n n ℂ) j b) • X (w, i, j)) P) := by sorry

lemma realPairWeil_vacVector {x : GInf E s} {y : GInf E s'}
    (hx : ∀ w : NumberField.InfinitePlace E, (x w : Matrix n n ℂ) ∈ blockDiagAlg s)
    (hy : ∀ w : NumberField.InfinitePlace E, (y w : Matrix n' n' ℂ) ∈ blockDiagAlg s') :
    realPairWeil γ γ' (x, y) vacVector =
      (∏ w : NumberField.InfinitePlace E, ∏ σ ∈ ({1, -1} : Finset ℤˣ),
        principalMinor (y w) (s' · = σ) ^ (γ w - Nat.card {i : n // s i = -σ}) *
          principalMinor (x w) (s · = σ) ^ (Nat.card {i : n' // s' i = -σ} - γ' w)) •
        (vacVector : PairFock E s s') := by sorry

end

open Matrix Kronecker
  Fock Fintype Finset Space MvPolynomial Heisenberg.IsVacuum AutChar

variable {E : Type} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {γ γ' : NumberField.InfinitePlace E → ℤ} [WeilData E]
  (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
  {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}

@[simps]
abbrev pairThetaKer : ThetaKernel (𝒮 (S.hom T)) S T where
  ω := pairWeil S T a b
  θ := θ (S.hom T)
  continuous := by fun_prop
  rat_mul := by simp_all [← Prod.mk_mul_mk, pairWeil_of_mem_Gamma]

lemma pairWeil_integrated [HasWeight a γ ψ] [HasWeight b γ' ψ'] (x : GInf E s) (y : GInf E s')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((x, 1), y, 1) (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ γ' (x, y) v) f := by sorry

@[simp]
lemma pairWeil_integrated_fin (k : Gf E n) (k' : Gf E n')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((1, k), 1, k') (integrated (S.hom T) v f) =
      integrated (S.hom T) v (pairWeil S T a b ((1, k), 1, k') f) := by sorry

lemma pairWeil_integrated_right {S : Space E n s} {T : Space E n' s'} (a b : AutChar E)
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {f : 𝒮 (S.hom T)} [ha : HasWeight a γ ψ]
    (h : GInf E s') (v : Model (realHeisenberg (realSigns E (homSigns s s')))) :
    pairWeil S T a b (1, h, 1) (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ 0 (1, h) v) f := by sorry

lemma pairWeil_integrated_all {S : Space E n s} {T : Space E n' s'}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} {a b : AutChar E} [HasWeight a γ ψ]
    [HasWeight b γ' ψ'] (x : GInf E s) (k : Gf E n) (y : GInf E s') (k' : Gf E n')
    (v : Model (realHeisenberg (realSigns E (homSigns s s')))) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b ((x, k), y, k') (integrated (S.hom T) v f) =
      integrated (S.hom T) (realPairWeil γ γ' (x, y) v) (pairWeil S T a b (k, k') f) := by sorry

end PairReal

lemma exists_level_pairWeil {E : Type*} {n n' : Type} {s : n → ℤˣ} {s' : n' → ℤˣ} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {S : Space E n s} {T : Space E n' s'} (a b : AutChar E) {f : 𝒮 (S.hom T)}
    (hf : f ∈ (S.hom T).finitePart) :
    ∃ (K : OpenSubgroup (Gf E n)) (K' : OpenSubgroup (Gf E n')), ∀ k ∈ K, ∀ k' ∈ K',
      pairWeil S T a b ((1, k), 1, k') f = f := by sorry

end New

namespace New.Space

open Matrix Prod

section HomAtPoint

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} (V : Space E ι ε)
  (V' : Space E ι' ε') [A : WeilData E] (x y : Matrix ι' ι (𝔸 E))

def homAtPoint : Matrix ι' ι (𝔸 E) →+ ι' × ι → 𝔸 E :=
  show Matrix ι' ι (𝔸 E) →+ ι' × ι → 𝔸 E from AddMonoidHom.mk'
    (matrixToVec <| V'.x⁻¹.val * · * V.x.val) (by simp [Matrix.mul_add, Matrix.add_mul])

abbrev homBicharacter : ℂ :=
  (adelicHeisenberg E (homSigns ε ε')).β (V.homAtPoint V' x) (V.homAtPoint V' y)

end HomAtPoint

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε}
  {V' : Space E ι' ε'} [A : WeilData E]
  (x y : Matrix ι' ι (𝔸 E)) (a : ∀ (n : Type) [Fintype n], AutChar E)

abbrev twistedPairWeil : G E ε × G E ε' →* 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') :=
  pairWeil V V' (a ι) (a ι')

lemma homBicharacter_eq :
    V.homBicharacter V' x y =
      stdAddChar E (toAdele (A.j / 2) * (V.formAdjoint V' y * x).trace) := by sorry

lemma finCoord_homAtPoint :
    finCoord (V.homAtPoint V' x) =
      matrixToVec (A.α⁻¹.val • (V'.xFin⁻¹.val * x.map snd * V.xFin.val)) := by sorry

abbrev homHeisenbergOp : 𝒮 (V.hom V') →L[ℂ] 𝒮 (V.hom V') := (V.hom V').ϱ (V.homAtPoint V' x)

def IsThetaLift {O : Type*} (κ : NumberField.InfinitePlace E → ℕ → ℕ)
    (e e' : NumberField.InfinitePlace E → ℤ) (a : O → (n : Type) → [Fintype n] → AutChar E)
    (k : O → ((stdSpace E ι).hom (stdSpace E ι')).finitePart →ₗ[ℂ]
        AlgForm (E := E) ι κ e →ₗ[ℂ] AlgForm ι' κ e') : Prop :=
  ∀ (P : MvPolynomial (NumberField.InfinitePlace E × ι' × ι) ℂ) (t : (WeylIndex ι κ → ℂ) →ₗ[ℂ] ℂ),
    ∃ t' : (WeylIndex ι' κ → ℂ) →ₗ[ℂ] ℂ,
    ∀ (o : O) (Φ : ↥((stdSpace E ι).hom (stdSpace E ι')).finitePart)
      (φ : ↥(AlgForm ι κ e)) (h : G E 1),
    ∫ g : G E 1, θ ((stdSpace E ι).hom (stdSpace E ι'))
          (twistedPairWeil (a o) (g, h)
            (integrated ((stdSpace E ι).hom (stdSpace E ι'))
              (Fock.polyVector (realSigns E (homSigns 1 1)) P) Φ.val)) *
        algFormCoeff 1 t φ g ∂(stdSpace E ι).quotMeasure =
      algFormCoeff 1 t' (k o Φ φ) h

end New.Space

end
