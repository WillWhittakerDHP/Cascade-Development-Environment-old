import CascadeMemory.Observation.Recovery.PastRecovery
import CascadeMemory.Observation.Retention.PastTargets

/-!
# Recovering the past when the step is injective only on the admitted initial states

If the `k`-fold step is injective on the admitted initial family, the filtered set at time `k` recovers the compatible
initial states (`past_eq_inter_preimage_of_injOn`).  The step itself need not be injective: the map that erases a
coordinate loses nothing on the states where that coordinate is already erased (`ErasingMap.state_recoverable`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PastRecovery

open Filtering Retention

theorem past_eq_inter_preimage_of_injOn {M O : Type} (Obs : M → O → Prop) (f : M → M) {P : Set M} {k : ℕ}
    (hf : Set.InjOn f^[k] P) (y : ℕ → O) :
    pastCompat (fun m m' => m' = f m) Obs P y k =
      P ∩ f^[k] ⁻¹' filt (fun m m' => m' = f m) Obs P y k := by
  have ends : ∀ {m x}, x ∈ filt (fun m m' => m' = f m) Obs {m} y k → x = f^[k] m := by
    intro m x hx
    rw [← consistent_eq_filt] at hx
    obtain ⟨h, h0, hR, -, rfl⟩ := hx
    have : ∀ i ≤ k, h i = f^[i] m := fun i hi => by
      induction i with
      | zero => exact h0
      | succ i ih => rw [hR i (by omega), ih (by omega), Function.iterate_succ_apply']
    exact this k le_rfl
  ext m
  rw [mem_pastCompat_iff]
  refine and_congr_right fun hm => ⟨fun ⟨x, hx⟩ => ?_, fun h => ?_⟩
  · exact (mem_filt_iff ..).2 ⟨m, hm, ends hx ▸ hx⟩
  · obtain ⟨n, hn, hx⟩ := (mem_filt_iff ..).1 h
    obtain rfl := hf hm hn (ends hx)
    exact ⟨_, hx⟩

theorem Examples.ErasingMap.state_recoverable (k : ℕ) : Resolves {p | p.2 = false} (f^[k]) id := by
  have : ∀ p : Bool × Bool, p.2 = false → f^[k] p = p := fun p hp =>
    Function.iterate_fixed (Prod.ext rfl hp.symm) k
  exact fun p hp p' hp' h => by rwa [this p hp, this p' hp'] at h

end Cascade.Observation.Recovery.PastRecovery
