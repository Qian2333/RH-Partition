import Lib.Base

lemma New.Seesaw.index_pi_univ {I : Type*} {G : I → Type*} [Fintype I] [∀ i : I, Group (G i)]
    (H : ∀ i : I, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i : I, (H i).index := by sorry

