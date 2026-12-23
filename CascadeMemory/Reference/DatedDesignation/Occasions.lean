import Cascade.Reference
import Mathlib.Data.Nat.Pairing

/-!
# Reports made on different occasions

One interpretation for each occasion is one interpretation in which every description and attribute carries its
occasion (`joinOccasions`).  A report keeps its meaning (`reportHolds_at`), so reports with one description, one attribute
and opposite claims conflict only if they are of one occasion.  When each occasion has an admitted interpretation and no law
links the occasions, a question about one of them keeps its possible answers: this is `Set.eval_image_univ_pi`.
-/

set_option autoImplicit false

namespace Cascade.Reference.DatedDesignation

open Cascade

/-- The bearers, and which of them exist, are common to the occasions; what a description denotes and the attributes
of a bearer belong to one. -/
def joinOccasions (W : ℕ → World) (ex : ℕ → Bool) : World where
  ref d := (W d.unpair.1).ref d.unpair.2
  ex := ex
  val a := (W a.unpair.1).val a.unpair.2

/-- The report `r`, made of the occasion `o`. -/
def _root_.Cascade.Report.at (r : Report) (o : ℕ) : Report :=
  { r with desc := Nat.pair o r.desc, attr := Nat.pair o r.attr }

theorem reportHolds_at (W : ℕ → World) (ex : ℕ → Bool) (r : Report) (o : ℕ) (p : Policy) :
    reportHolds (joinOccasions W ex) (r.at o) p ↔ reportHolds (W o) r p := by
  cases p <;> simp [reportHolds, joinOccasions, Report.at]

end Cascade.Reference.DatedDesignation
