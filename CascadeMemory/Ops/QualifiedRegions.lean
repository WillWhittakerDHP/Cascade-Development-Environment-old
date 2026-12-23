import Reduce.Prepare

/-!
# Endpoint regions of a quantified argument

`Reduce.region` gives a bound variable every allowed blob.  If the qualification of the quantifier confines the variable
to a list of descriptions, the union of their candidate regions is enough: in an admissible interpretation over an
acyclic organization, one settled cone between two such unions has the link meaning at every pair of descriptions taken
from the two lists (`linkSem_iff_viewSem`).
-/

set_option autoImplicit false

namespace Cascade.Ops.QualifiedRegions

open Prep Reduce

/-- The allowed blobs that hold a candidate referent of some description in `D`. -/
def regionOf (I : Input) (dm : Descent) (D : List ℕ) : List (Fin I.org.n) :=
  (ends I.org dm).filter fun a => D.any fun d => decide (a ∈ region I dm (.d d))

theorem mem_regionOf {I : Input} {dm : Descent} {D : List ℕ} {a : Fin I.org.n} :
    a ∈ regionOf I dm D ↔ ∃ d ∈ D, a ∈ region I dm (.d d) := by
  simp only [regionOf, List.mem_filter, List.any_eq_true, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨d, -, h⟩
  exact (List.mem_filter.1 h).1

theorem linkSem_iff_viewSem {I : Input} {W : World} (hW : Admissible I W) (hc : I.org.H.acyclicCheck = true)
    (edges : List GEdge) (ℓ : ℕ) (dm : Descent) {D E : List ℕ} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ E) :
    LinkSem edges ℓ dm I W x y ↔
      ViewSem I.org ⟨cone I.org.n (ctxEdges (known I) (dm.edgesOf I.org edges)) (regionOf I dm D) (regionOf I dm E) ℓ,
        ℓ, regionOf I dm D, regionOf I dm E⟩ W x y := by
  have allows {D a} (h : a ∈ regionOf I dm D) : dm.Allows I.org a := by
    obtain ⟨d, -, h⟩ := mem_regionOf.1 h
    exact allows_of_mem_region h
  constructor
  · rintro ⟨b, c, hb, hc', a, z, haA, hzA, hcb, hcc, k, hk1, hk2, hw⟩
    have ha := mem_regionOf.2 ⟨x, hx, mem_region_of hW hc dm (.d x) [] hb haA hcb⟩
    have hz := mem_regionOf.2 ⟨y, hy, mem_region_of hW hc dm (.d y) [] hc' hzA hcc⟩
    exact ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2,
      (gwalk_cone_iff ha hz hk2).2 ((gwalk_ctx_iff (known_sound hW)).2 hw)⟩
  · rintro ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    exact ⟨b, c, hb, hc', a, z, allows ha, allows hz, hcb, hcc, k, hk1, hk2,
      (gwalk_ctx_iff (known_sound hW)).1 ((gwalk_cone_iff ha hz hk2).1 hw)⟩

end Cascade.Ops.QualifiedRegions
