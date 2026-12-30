import Lib.GaloisRep.Main.OddRank

open NumberField Polynomial New.AlgHeckeChar Filter New.Variety Submodule AlgEquiv

lemma New.GaloisRep.avatar_baseChange {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E L : Type} [Field E]
    [EmbeddedNumberField E] [IsTotallyComplex E] [Field L] [EmbeddedNumberField L] [IsCMField L]
    [Algebra E L] [IsScalarTower E L Ω] (θ : AlgHeckeChar E) (g : Gal(Ω/L)) :
    (θ.baseChange (E := L)).avatar g = θ.avatar (restrictScalarsHom E g) := by sorry

lemma New.GaloisRep.exists_eigenform_rank_one {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {w : FinPlace E} (hw : w.IsSplit) (κ : Weight E) :
    ∃ f ∈ (stdSpace E (Fin 1)).forms κ, ∃ P : FinPlace E → ℂ[X],
      IsEigenform f P ∧ HasHeckePolyAt f w hw (P w) := by sorry

lemma New.GaloisRep.avatarCompatAt_of_isSplit {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E : Type}
    [Field E] [EmbeddedNumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] {w : FinPlace E}
    (hw : w.IsSplit) (θ : AlgHeckeChar E) :
    AvatarCompatAt w θ := by sorry

lemma New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040 {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {E : Type} [Field E] [EmbeddedNumberField E] {w : FinPlace E} [IsCMField E]
    [HasPrimitiveRoot5040 E] (θ : AlgHeckeChar E) :
    AvatarCompatAt w θ := by sorry

