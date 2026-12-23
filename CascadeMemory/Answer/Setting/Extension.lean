import Cascade.Answer.Setting

/-! # Extending a setting by added vocabulary -/

set_option autoImplicit false

namespace Cascade.Answer

/-- What an extension of the setting `S` by added vocabulary owes: a setting, its account, the questions and answers of
`S` posed in it, and a proof that the added vocabulary is conservative over the questions that do not read it.
Conservativity is an obligation: it does not follow from only adding vocabulary, and it can fail when the added
vocabulary has no admissible interpretation (`Cascade.Family.expand_cover_iff`). -/
structure Setting.Extension (S : Setting) where
  E : Setting
  account : E.Account
  embed : S.Q → E.Q
  embedAns : S.A → E.A
  /-- the question reads the added vocabulary -/
  Reads : S.Q → Prop
  conservative : ∀ q, ¬ Reads q → ∀ a, E.Correct (embed q) (embedAns a) ↔ S.Correct q a

end Cascade.Answer
