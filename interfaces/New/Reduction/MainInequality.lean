import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

namespace New

open Real Finset Data Module Submodule

theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by sorry

end New
