import Lib.ClassField.Global.NormTheorems

open QuotientGroup Subgroup New QZChar Nat

lemma New.chebotarev {K : Type} [Field K] [NumberField K] [Algebra K Ω] {W : Set Gal(Ω/K)}
    (hW : IsOpen W) (hW_ne : W.Nonempty) {S : Set (FinPlace K)} (hS : S.Finite) :

    ∃ v : FinPlace K, v ∉ S ∧
      v.q.Prime ∧
      ∃ A : ClosurePlace,
        IsPlaceOver A v ∧

        ∃ σ ∈ W,
          IsFrob A v.q σ ∧

          ∀ τ : Gal(Ω/K), IsFrob A v.q τ → τ ∈ W := by sorry

