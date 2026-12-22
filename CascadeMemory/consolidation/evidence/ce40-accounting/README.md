# The accounting against 1.0.1 (CE-40.2)

What becomes of each declaration of Cascade 1.0.1's mathematics in the prospective whole body: the foundation under
[foundation-plan.json](../../foundation-plan.json), with the corpus of `main` at `69962bec` under the module root
`Cascade`. Written for CE-41. The numbers are in `result.json` and the declarations in `records.tsv.gz` (name, module, class or reason,
new name). They come from [accounting.py](../../accounting.py) and `compare.py`; nothing here is authored but this page.

**Read the classes as conditional.** Nobody has moved the foundation. On `main` as it stands the comparison is
31,855 M0 and says nothing, because `main` reads the pinned release itself. The classes below compare the release with a
*projection*: today's compiled facts, corpus included, with each name carried where the plan, `relocate.py` and Lean's own naming would
put it. They say what the plan yields if it is carried out and nothing else is edited. A rebuilt body has to confirm them.

| | all | written by hand |
|---|---:|---:|
| M0, unchanged | 12,971 | 3,740 |
| M1, moved or naming something that moves, if the plan is enacted | 18,050 | 6,119 |
| M2 | 0 | 0 |
| M3 | 0 | 0 |
| unresolved | 834 | 362 |
| **population** | **31,855** | **10,221** |

628 of the M0 are stated, further down, with something that moves: same names in the declaration, same mathematics under σ.

## Settled

- **The population** (decision 59): 281 modules, 17 of them without declarations. The `.olean` files, read by a separate Lean program, hold
  the same 31,855 names module by module, and the 325 Lean sources are the release commit's blobs. Left out: `Audit` (51 declarations); `Main` (27) and `Docs` (31),
  which decision 59 does not name but which are executables, engineering under DESIGN §14; `tests`, `controls`, `bench` and
  `clients`, which the build does not compile. Nothing in the population is stated with or proved from what is left out. No module went unread.
- **σ.** The plan moves 141 modules and renames 17,447 declarations, without a collision and without taking a name in
  use. No ledger entry of the corpus moves a declaration of 1.0.1, except those of five ledgers (`foundation`,
  `p2-foundation`, `s2-f-*`): 217 merges made on the unadopted candidate (Cascade #5, issue #516). They are not on `main`, so they are set aside,
  listed in `result.json` and not composed.
- **No statement, body, attribute, axiom or computability changes**, and nothing is locally identical with a changed context.
  The classes needed no recovery, so none was attempted for them and none rejected.

## Not settled

1. **Four instance names** (all 834 unresolved). Lean named `Combined.Public.instAddNE_combined`, `instMulNE_combined`,
   `instOfNatNE_combined` and `Combined.instDecidableEqGEdge_combined` after the module root, which it does only while nothing in the instance's type is
   declared under that root. Under one root `Cascade` it leaves the suffix off. The plan's namespace rule keeps it, so the plan has no
   right successor for the four, nor for what is stated with them. Add the four names in `result.json` (`unresolved.roots`) to the plan's `declarations`, or name the instances in the
   source: with them the projection has 13,268 M0, 18,587 M1 and nothing unresolved. Two corpus instances ending in `_cascadeMemory` lose
   their suffix the same way.
2. **Whether the enacted body is the projected one.** Only its compiled facts can say. Rerun with `--unified`.
3. **What printing does.** 51 derived `Repr` instances print a constructor's full name, so `repr` will give `Cascade.Form.…`. The
   engine counts that as M1, the string being σ's image. DESIGN's table makes a changed evaluation M3 by default. CE-41 has to
   say which it is before a number is proposed.
4. **Thirteen declarations write a moved name inside a string** (`procedure := "Form.Pres.askQ: …"`). No tool edits strings. Left alone they
   name something that is gone. Corrected, their bodies change, which is M3 and makes the edition major.
5. **The families waiting on the foundation** (#516): 114, of which 107 lie inside it and 7 include a corpus declaration.
   Adding a stronger corpus result beside an adopted one is minor; replacing the adopted one is major (decision 95).
   Another 49 families across the two sides were examined and kept as different, and 2 are pinned history. Members and reasons are in
   [residuals.json](../../residuals.json); the ids are in `result.json`. The seven:

   | family | adopted | corpus |
   |---|---|---|
   | `G-29ec2f9c6b27830f` | `Cascade.Support.shrink_minimal` | `…DeletionFilter.shrink_minimal_unconditional`, without the hypothesis |
   | `E-021f805225de6b8f` | `Cascade.Assembly.Amalg` | `…LocalAmalgamation.LocalAmalg`, the general construction |
   | `O-40c952ca6ca14a35` | `Organization.Redescription.Joint.Section.jointConservative` | `…RelaxedSection.RelSection.jointConservative` |
   | `B-a1c44db7fa3d32bb` | `Form.Pres.eqvGen_invariant` | `…Identifications.eq_of_eqvGen`, more universes |
   | `M-e60bd276ccdf69a8` | `Organization.Incidence.wholesOf` | `…ResponseWarrants.B`, more universes |
   | `D-397fb97be9918b2b` | `Cascade.Examples.Standin.ed` and two copies | `…ExactCap.Examples.ge` |
   | `D-c00edb89da598108` | `Combined.W0`, `Reduce.worldAny` | `…DescriptionWitnesses.Wm` |

   `recoveries.json` asks how the candidate's merges would class. Of the 217, 35 take one theorem into another that stands
   today: 23 old statements follow from the survivor by a recognized adapter and 12 were rejected, 9 of those with an adapter that was circular (the survivor is proved from
   the theorem it would replace, so its proof must be redone first). A rejection shows nothing about
   inequivalence: only four mechanical adapters were tried. The other 182 were not tried: 78 survivors exist only on the candidate, and 104 involve a definition.

## The version

At least **1.1.0** (minor): a bound, not a proposal. The corpus's additions alone give it. Items 3, 4 and 5 can each raise it to major. No number can
be calculated while anything is unresolved or B is a projection.

## Rerun

With the foundation provisioned (`scripts/provision-session.sh`), `. scripts/env.sh`, and `CASCADE_FOUNDATION`, `CASCADE_CONSOLIDATION_PORTABLE=1`,
`CASCADE_CONSOLIDATION_DATA=DATA` and Lean's `bin` on `PATH` as in `.github/workflows/memory.yml`:

```
cd CascadeMemory/consolidation
python3 tree.py build -j 3 && python3 finder.py dump -j 3 && python3 finder.py families      # 13 min, 1 min, 10 s
python3 relocate.py plan-check --foundation DATA/dump --corpus DATA/dump --plan foundation-plan.json
python3 accounting.py run --dump DATA/dump --families DATA/families/families.json --tag-source CASCADE_CHECKOUT --out OUT
python3 accounting.py recoveries --dump DATA/dump --out OUT
```

`run` exits 1 if a check fails or either planted defect (a dropped declaration, a retargeted reference) goes unseen. Once the plan is
enacted and built, add `--unified DUMP_OF_THE_ENACTED_BODY`: the same comparison then reads it in place of the projection, and its classes are
findings. Tests: `tests/accounting_test.py`.
