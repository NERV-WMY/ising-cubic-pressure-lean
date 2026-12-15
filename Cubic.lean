import Cubic.Pressure
import Cubic.Kernel
import Cubic.Polynomial
import Cubic.Free
import Cubic.FirstTerms

/-! Public statements of the simple-cubic pressure formula. -/

noncomputable section
namespace Cubic
open Filter Topology

/-- Equations (1)–(4). The thermodynamic limit and both error statements
use the same explicitly defined sequence of angular integrals. -/
theorem pressure_formula (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (periodicPressure K) atTop (𝓝 (pressure K)) ∧
    Summable (fun j => |term K j|) ∧
    (∀ M : ℕ, 1 ≤ M → |pressure K - approxPressure K M| ≤ tail M) ∧
    (∀ N : ℕ, 3 ≤ N → |periodicPressure K N - pressure K| ≤ 2 * tail N) :=
  ⟨pressure_limit hK, (series_summable hK).abs, fun _ => truncation hK,
    fun _ => torus_error hK⟩

/-- The same limit with the sum, weight, angular ratio and side length visible.
The index j starts at zero, so the paper's n = j + 2 and L = j + 3. -/
theorem two_angle_limit (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (periodicPressure K) atTop
      (𝓝 (3*K + ∑' j : ℕ, 3 / (2 * (((j+2:ℕ):ℝ) - 1) * (((j+2:ℕ):ℝ) + 2)) *
        (1 - outer (j+2) (ratio (j+3) (Real.exp (-2*K)))))) :=
  pressure_limit hK

theorem polynomial_degree (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ 3*(n-1) ∧
      ∀ K : ℝ, 0 ≤ K → P.eval (Real.exp (-4*K)) = coefficient K n :=
  coefficient_polynomial n hn

/-- Well-defined division and pointwise nonnegativity for the outer integral. -/
theorem angular_sign (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    let z := (radius n:ℂ) * Complex.exp (Complex.I * (t:ℂ))
    let q := Real.exp (-2*K)
    innerAngle (n+1) q z false ≠ 0 ∧
      0 ≤ kernel n t * (ratio (n+1) q z).re := by
  intro z q
  have hq : 0 < q := Real.exp_pos _
  have hu : q ≤ 1 := q_le hK
  refine ⟨denominator _ hq hu hn _, mul_nonneg (kernel_nonneg hn _) ?_⟩
  obtain ⟨s⟩ := has_spectrum (n+1) hq hu
  rw [ratio_eq _ hq hu]
  refine s.nonneg _ ?_
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ radius n := by
    unfold radius
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  change ‖(radius n:ℂ) * FilterProof.unitPt t‖ < 1
  rw [FilterProof.norm_radialPt hr t]
  unfold radius
  exact sub_lt_self _ (by positivity)

/-- Absolute convergence is uniform on the full physical half-line. -/
theorem uniform_absolute :
    TendstoUniformlyOn (fun m K => ∑ j ∈ Finset.range m, |term K j|)
      (fun K => ∑' j, |term K j|) atTop (Set.Ici 0) := by
  apply tendstoUniformlyOn_tsum_nat (f := fun j K => |term K j|) w_sum
  intro j K hK
  simpa only [Real.norm_eq_abs, abs_abs] using term_bound hK j

end Cubic
