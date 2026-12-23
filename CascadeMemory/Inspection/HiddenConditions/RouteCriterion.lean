import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-! B3-A05 retrospective consequences, on the returned static route and charge laws.
The route criterion is extensional. A route is identified here by its set of
required passing members. It makes no claim about measured physical transport. -/

namespace Cascade.Inspection.HiddenConditions.RouteCriterion

open SealAndCheckValve Cascade.Assembly

/-- Some listed route is entirely passing. -/
def leaks {P : Type*} (routes : Set (Set P)) (passing : Set P) : Prop :=
  ∃ r ∈ routes, r ⊆ passing

/-- Every full-positive reading is detected exactly when every full route
contains a monitored route, if all passing sets are admissible. -/
theorem route_implication_iff {P : Type*} (full seen : Set (Set P)) :
    (∀ w, leaks full w → leaks seen w) ↔ ∀ r ∈ full, ∃ s ∈ seen, s ⊆ r := by
  constructor
  · intro h r hr
    exact h r ⟨r, hr, Set.Subset.rfl⟩
  · rintro h w ⟨r, hr, hrw⟩
    obtain ⟨s, hs, hsr⟩ := h r hr
    exact ⟨s, hs, hsr.trans hrw⟩

theorem exact_submenu_iff {P : Type*} {full seen : Set (Set P)} (h : seen ⊆ full) :
    (∀ w, leaks full w ↔ leaks seen w) ↔ ∀ r ∈ full, ∃ s ∈ seen, s ⊆ r := by
  constructor
  · exact fun e => (route_implication_iff full seen).mp (fun w => (e w).mp)
  · intro e w
    refine ⟨(route_implication_iff full seen).mpr e w, ?_⟩
    rintro ⟨s, hs, hsw⟩
    exact ⟨s, h hs, hsw⟩

/-- The exact criterion on an arbitrary admitted family: each full route
forces detection only in those admitted passing sets that contain it.  The admitted family `adm` is a supplied premise
about which routes can pass together; agreement of the two readings in the observed cases does not establish it. -/
theorem relative_detection_iff {P : Type*} (full seen adm : Set (Set P)) :
    (∀ w ∈ adm, leaks full w → leaks seen w) ↔
      ∀ r ∈ full, ∀ w ∈ adm, r ⊆ w → ∃ s ∈ seen, s ⊆ w := by
  constructor
  · exact fun h r hr w hw hrw => h w hw ⟨r, hr, hrw⟩
  · rintro h w hw ⟨r, hr, hrw⟩
    exact h r hr w hw hrw

/-- Restricted admission can make incomparable routes observationally equivalent. -/
theorem correlated_routes :
    let full : Set (Set Bool) := {{false}, {true}}
    let seen : Set (Set Bool) := {{false}}
    let adm : Set (Set Bool) := {w | false ∈ w ↔ true ∈ w}
    (∀ w ∈ adm, leaks full w ↔ leaks seen w) ∧
       ¬ (∀ w, leaks full w ↔ leaks seen w) := by
  dsimp only
  constructor
  · intro w h
    change (false ∈ w ↔ true ∈ w) at h
    simp [leaks, h]
  · intro e
    have h := e ({true} : Set Bool)
    simp [leaks] at h

def routeSets (org : SealAndCheckValve.Org) : Set (Set SealAndCheckValve.Part) :=
  {s | ∃ r ∈ org, s = {p | p ∈ r}}

def passing (x : SealAndCheckValve.Inside) : Set SealAndCheckValve.Part := {p | SealAndCheckValve.passes p x = true}

theorem route_reading (org : SealAndCheckValve.Org) (x : SealAndCheckValve.Inside) :
    SealAndCheckValve.isolates org x = false ↔ leaks (routeSets org) (passing x) := by
  classical
  simp [SealAndCheckValve.isolates, leaks, routeSets, passing, Set.subset_def]

/-- Abstract passing-set independence is realized by the returned four static member laws. -/
theorem charged_realizes (w : Set SealAndCheckValve.Part) : ∃ x : SealAndCheckValve.Inside, x.sewer = .charged ∧ passing x = w := by
  classical
  refine ⟨SealAndCheckValve.xs (if SealAndCheckValve.Part.trap ∈ w then 0 else 1) (if SealAndCheckValve.Part.check ∈ w then .stuck else .closes)
    (if SealAndCheckValve.Part.cleanout ∈ w then .loose else .seated) (if SealAndCheckValve.Part.vent ∈ w then .clear else .blocked)
    .charged, rfl, ?_⟩
  ext p
  cases p <;> simp [passing, SealAndCheckValve.passes, SealAndCheckValve.xs]

theorem charged_coverage_iff (full seen : SealAndCheckValve.Org) :
    (∀ x : SealAndCheckValve.Inside, x.sewer = .charged → SealAndCheckValve.isolates full x = false → SealAndCheckValve.isolates seen x = false) ↔
      ∀ r ∈ routeSets full, ∃ s ∈ routeSets seen, s ⊆ r := by
  rw [← route_implication_iff]
  constructor
  · intro h w hw
    obtain ⟨x, hc, hx⟩ := charged_realizes w
    rw [← hx] at hw ⊢
    exact (route_reading seen x).mp (h x hc ((route_reading full x).mpr hw))
  · intro h x hc hx
    exact (route_reading seen x).mpr (h (passing x) ((route_reading full x).mp hx))

/-- With the act outside, a charged isolating state creates the three admitted corners
of the forbidden rectangle. A quiet context is available independently. -/
theorem silent_charge_obstructs (org : SealAndCheckValve.Org) (x : SealAndCheckValve.Inside) (hc : x.sewer = .charged)
    (hi : SealAndCheckValve.isolates org x = true) {I : Type} (S : PreSurgery (SealAndCheckValve.Γ org) SealAndCheckValve.Inside Drain.Outside I)
    (hs : S.ins = Prod.fst) (ho : S.out = Prod.snd) : ¬ Amalg S := by
  let z := SealAndCheckValve.xs 0 .stuck .loose .clear .quiet
  let u : Drain.Outside := ⟨false,false⟩
  let t : Drain.Outside := ⟨true,false⟩
  have a : (z,u) ∈ SealAndCheckValve.Γ org := by simp [SealAndCheckValve.Γ, SealAndCheckValve.lawful, SealAndCheckValve.gasAtFixture, z, SealAndCheckValve.xs, u]
  have b : (x,u) ∈ SealAndCheckValve.Γ org := by simp [SealAndCheckValve.Γ, SealAndCheckValve.lawful, SealAndCheckValve.gasAtFixture, u, hc, hi]
  have c : (x,t) ∈ SealAndCheckValve.Γ org := by simp [SealAndCheckValve.Γ, SealAndCheckValve.lawful, SealAndCheckValve.gasAtFixture, t, hc, hi]
  have e1 := S.compat _ a
  have e2 := S.compat _ b
  have e3 := S.compat _ c
  rw [hs, ho] at e1 e2 e3
  intro amalg
  obtain ⟨m, hm, hm1, hm2⟩ := amalg _ a _ c (by rw [hs,ho]; exact e1.trans (e2.symm.trans e3))
  rw [hs] at hm1
  rw [ho] at hm2
  have eqm : m = (z,t) := Prod.ext hm1 hm2
  rw [eqm] at hm
  simp [SealAndCheckValve.Γ, SealAndCheckValve.lawful, z, SealAndCheckValve.xs, t] at hm

/-- If every charged inside leaks, the global gas value is the charged bit.
The ordinary exterior cut can then use that single bit as its interface. -/
def exteriorCut (org : SealAndCheckValve.Org) : PreSurgery (SealAndCheckValve.Γ org) SealAndCheckValve.Inside Drain.Outside Bool where
  ins := Prod.fst
  out := Prod.snd
  ι := SealAndCheckValve.gasAtFixture org
  κ := Drain.Outside.odor
  compat m hm := by
    change SealAndCheckValve.lawful org m = true at hm
    simp only [SealAndCheckValve.lawful, Bool.and_eq_true, beq_iff_eq] at hm
    exact hm.1.symm

theorem exterior_amalg_iff (org : SealAndCheckValve.Org) :
    Amalg (exteriorCut org) ↔ ∀ x : SealAndCheckValve.Inside, x.sewer = .charged → SealAndCheckValve.isolates org x = «false» := by
  constructor
  · intro h x hc
    cases hx : SealAndCheckValve.isolates org x with
    | false => rfl
    | true => exact False.elim ((silent_charge_obstructs org x hc hx (exteriorCut org) rfl rfl) h)
  · intro h
    have gas (x : SealAndCheckValve.Inside) : SealAndCheckValve.gasAtFixture org x = (x.sewer == .charged) := by
      cases hc : x.sewer with
      | quiet => simp [SealAndCheckValve.gasAtFixture, hc]
      | charged => simp [SealAndCheckValve.gasAtFixture, hc, h x hc]
    rintro ⟨x,u⟩ hu ⟨y,t⟩ ht eqv
    change SealAndCheckValve.gasAtFixture org x = t.odor at eqv
    refine ⟨(x,t), ?_, rfl, rfl⟩
    change SealAndCheckValve.lawful org (y,t) = true at ht
    change SealAndCheckValve.lawful org (x,t) = true
    simp only [SealAndCheckValve.lawful, Bool.and_eq_true, beq_iff_eq] at ht ⊢
    rw [← gas x, eqv, ht.1, gas y]
    exact ⟨rfl, ht.2⟩

theorem some_exterior_interface_iff (org : SealAndCheckValve.Org) :
    (∃ (I : Type) (S : PreSurgery (SealAndCheckValve.Γ org) SealAndCheckValve.Inside Drain.Outside I),
      S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔
      ∀ x : SealAndCheckValve.Inside, x.sewer = .charged → SealAndCheckValve.isolates org x = «false» := by
  constructor
  · rintro ⟨I,S,hs,ho,ha⟩ x hc
    cases hx : SealAndCheckValve.isolates org x with
    | false => rfl
    | true => exact False.elim ((silent_charge_obstructs org x hc hx S hs ho) ha)
  · exact fun h => ⟨Bool, exteriorCut org, rfl, rfl, (exterior_amalg_iff org).mpr h⟩

/-- Every member can be closed simultaneously. The exceptional route families
are precisely those with an empty, hence unconditionally traversable, route.  The type of route lists allows that route
as a boundary case; it models no physical component. -/
theorem outside_interface_iff_empty_route (org : SealAndCheckValve.Org) :
    (∃ (I : Type) (S : PreSurgery (SealAndCheckValve.Γ org) SealAndCheckValve.Inside Drain.Outside I),
      S.ins = Prod.fst ∧ S.out = Prod.snd ∧ Amalg S) ↔ [] ∈ org := by
  rw [some_exterior_interface_iff]
  constructor
  · intro h
    obtain ⟨x,hc,hx⟩ := charged_realizes ∅
    obtain ⟨s, ⟨r,hr,he⟩, hs⟩ := (route_reading org x).mp (h x hc)
    rw [hx, he] at hs
    cases r with
    | nil => exact hr
    | cons p r => exact False.elim (hs (by simp : p ∈ {z | z ∈ p :: r}))
  · intro hempty x _
    apply (route_reading org x).mpr
    exact ⟨∅, ⟨[],hempty,by ext; simp⟩, Set.empty_subset _⟩

/-- Rectangularity of the complement fails too: the whole is neither a purely unary
disjunction nor a purely unary conjunction. The trap/valve block itself is an OR. -/
theorem whole_not_unary_or :
    ¬ ∃ (a : Drain.Depth → Bool) (b : Check → Bool) (c : Drain.Plug → Bool) (d : Drain.Vent → Bool)
        (e : Drain.Sewer → Bool), ∀ x : SealAndCheckValve.Inside,
        SealAndCheckValve.isolates SealAndCheckValve.orgOut x = (a x.depth || b x.check || c x.plug || d x.vent || e x.sewer) := by
  rintro ⟨a,b,c,d,e,h⟩
  have off₁ := h (SealAndCheckValve.xs 0 .stuck .seated .clear .quiet)
  have off₂ := h (SealAndCheckValve.xs 2 .stuck .loose .clear .quiet)
  have on₃ := h (SealAndCheckValve.xs 2 .stuck .seated .clear .quiet)
  change false = (a 0 || b .stuck || c .seated || d .clear || e .quiet) at off₁
  change false = (a 2 || b .stuck || c .loose || d .clear || e .quiet) at off₂
  change true = (a 2 || b .stuck || c .seated || d .clear || e .quiet) at on₃
  revert off₁ off₂ on₃
  generalize a 0 = a₀
  generalize a 2 = a₂
  generalize b .stuck = bs
  generalize c .seated = cs
  generalize c .loose = cl
  generalize d .clear = dc
  generalize e .quiet = eqt
  decide +revert

/-- Complete one-step possibility field for a specified current assembly under the
returned one-unit loss law. Possible success is current success; possible failure
tests the worst permitted loss. Outside evidence has already been fixed or discharged. -/
theorem later_answer_iff (x : SealAndCheckValve.Inside) (b : Bool) :
    (∃ d : Drain.Depth, d.val ≤ x.depth.val ∧ x.depth.val ≤ d.val + 1 ∧
        SealAndCheckValve.isolates SealAndCheckValve.orgOut {x with depth := d} = b) ↔
    (if b then (x.plug = .seated ∧ (x.check = .closes ∨ 1 ≤ x.depth.val))
          else (x.plug = .loose ∨ (x.check = .stuck ∧ x.depth.val ≤ 1))) := by
  revert x b
  decide

end Cascade.Inspection.HiddenConditions.RouteCriterion
