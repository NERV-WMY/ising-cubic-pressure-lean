import Cubic.Pressure
import Cubic.FirstTermsSpin

/-! The two displayed coefficient checks and the pressure through index three. -/

noncomputable section
namespace Cubic
open Finset

/-- Equation (5) at all nonnegative real couplings. -/
theorem first_terms (K : ℝ) (hK : 0 ≤ K) :
    let u := Real.exp (-4*K)
    coefficient K 2 = 1 - 2/3*u^3 ∧
    coefficient K 3 = 1 - u^3 - 2*u^5 + 7/3*u^6 ∧
    approxPressure K 3 = 3*K + 2/5*u^3 + 3/10*u^5 - 7/20*u^6 := by
  let q := Real.exp (-2*K)
  have hq : 0 < q := Real.exp_pos _
  have hu : Real.exp (-4*K) = q^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨μ, he, _⟩ := has_moments 3 hq (q_le hK)
  obtain ⟨h₁, h₂⟩ := First.first_two_moments (by decide) hq (q_le hK) he
  have c₂ : coefficient K 2 = 1 - 2/3*(q^2)^3 := by
    rw [stabilized (by decide) hK he (by decide) (by decide), B,
      sum_Ico_succ_top (show 1 ≤ 1 by decide), Ico_self, sum_empty, h₁]
    norm_num [h]
    ring
  have c₃ : coefficient K 3 = 1 - (q^2)^3 - 2*(q^2)^5 + 7/3*(q^2)^6 := by
    rw [stabilized (by decide) hK he (by decide) (by decide), B,
      sum_Ico_succ_top (show 1 ≤ 2 by decide), sum_Ico_succ_top (show 1 ≤ 1 by decide),
      Ico_self, sum_empty, h₁, h₂]
    norm_num [h]
    ring
  dsimp only
  rw [hu]
  refine ⟨c₂, c₃, ?_⟩
  rw [approxPressure, show 3 - 1 = (2 : ℕ) by decide, sum_range_succ, sum_range_succ,
    sum_range_zero]
  norm_num [term, w, c₂, c₃]
  ring

end Cubic

