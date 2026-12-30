import New.UpperBound.Divisibility.MarkedPrimes
import New.UpperBound.Objects.Rows

namespace New.Data

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ)

lemma charUnramifiedAt_rankTwist_of_N_mem (n : Type*) [Fintype n] (w : FinPlace D.E)
    (hw_N : ↑D.N ∈ w.asIdeal) :
    CharUnramifiedAt (rankTwist (D.chainChar ϑ j) n).baseChange.finPart w := by sorry

lemma spaceChar_rankTwist (i : ℕ) :
    (rankTwist (D.chainChar ϑ i) (D.X j)).spaceChar (Fintype.card (D.X j)) =
      (D.chainChar ϑ i).baseChange := by sorry

section Scalings

open TensorProduct

variable (w : D.piNPlaces)

lemma liftKernel_omega_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    (D.liftKernel ϑ j).ω (scalarFin (D.X j) z, scalarFin (D.X (j + 1)) z) = 1 := by sorry

theorem liftKernel_lift_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    (Φ : (D.homX j).finitePart) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) φ) =
      algFormRep D.columnCount (D.lastEntry (j + 1)) (scalarFin (D.X (j + 1)) z)
        ((D.liftKernel ϑ j).lift Φ φ) := by sorry

theorem liftKernel_lift_sub_scaling {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    (Φ : (D.homX j).finitePart) (ψ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (ψ - algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) ψ)
      =
      (D.liftKernel ϑ j).lift Φ ψ -
        algFormRep D.columnCount (D.lastEntry (j + 1)) (scalarFin (D.X (j + 1)) z)
          ((D.liftKernel ϑ j).lift Φ ψ) := by sorry

theorem liftKernel_lift_sub_scaling_eq_zero {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z)
    {Φ : (D.homX j).finitePart}
    (h_fix : (D.liftKernel ϑ j).ω (1, scalarFin (D.X (j + 1)) z) Φ = Φ) (ψ : D.FormX j) :
    (D.liftKernel ϑ j).lift Φ (ψ - algFormRep D.columnCount (D.lastEntry j) (scalarFin (D.X j) z) ψ)
      =
      0 := by sorry

theorem tensorChainLift_sub_scaling_eq_zero {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m) {z : unitary (𝔸f D.E)}
    (hz : D.IsScalingAt w z)
    (h_fix : TensorChain.map (fun i : ℕ ↦
      if i = j then (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) z) else 1) m t = t)
    (ψ : D.FormX 0) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift)
      (ψ - algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) ψ) m t = 0 := by sorry

theorem tensorChainLift_eq_zero_of_ramified {m j : ℕ} (hj : j < m)
    (t : TensorChain (fun i : ℕ ↦ (D.homX i).finitePart) m)
    (h_fix : TensorChain.map (fun i : ℕ ↦ if i = j then
      (D.liftKernel ϑ i).ω (1, scalarFin (D.X (i + 1)) (D.scalingGenerator w)) else 1) m t = t)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    TensorChain.lift (fun i : ℕ ↦ (D.liftKernel ϑ i).lift) φ.val m t = 0 := by sorry

theorem doubleLiftChain_eq_zero_of_ramified
    {τ : ∀ i : ℕ, (D.homX (2 * i)).finitePart ⊗[ℂ] (D.homX (2 * i + 1)).finitePart} {i p : ℕ}
    (hi : i < p)
    (h_fix : map LinearMap.id ((D.liftKernel ϑ (2 * i + 1)).ω
      (1, scalarFin (D.X (2 * i + 1 + 1)) (D.scalingGenerator w))) (τ i) = τ i)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    doubleLiftChain (D.liftKernel ϑ) τ p φ.val = 0 := by sorry

end Scalings

end New.Data
