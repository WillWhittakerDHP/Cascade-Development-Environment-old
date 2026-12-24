# The accounting against 1.0.1

What becomes of each declaration of Cascade 1.0.1's mathematics in the prospective whole body: the foundation under
[foundation-plan.json](../../foundation-plan.json), with the corpus of `main` at `69962bec` under the module root
`Cascade`. The numbers are in `result.json` and the declarations in `records.tsv.gz` (name, module, class or reason,
new name). They come from [accounting.py](../../accounting.py) and `compare.py`.

**The classes are conditional.** The comparison is of the release with a *projection*: compiled facts of the release and
the corpus, with each name carried where the plan, `relocate.py` and Lean's own naming put it. It holds if the plan is
carried out and nothing else is edited. The foundation has not been moved: `main` reads the pinned release itself, and
against that all 31,855 are M0.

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

- **The population**: 281 modules, 17 of them without declarations. The `.olean` files, read by a separate Lean program,
  hold the same 31,855 names module by module, and the 325 Lean sources are the release commit's blobs. Not in it: `Audit`
  (51 declarations), `Main` (27) and `Docs` (31), which are engineering; `tests`, `controls`, `bench` and `clients`,
  which the build does not compile. Nothing in the population is stated with or proved from what is left out.
- **σ.** The plan moves 141 modules and renames 17,447 declarations, without a collision and without taking a name in
  use. No ledger entry of the corpus moves a declaration of 1.0.1, except those of five ledgers (`foundation`,
  `p2-foundation`, `s2-f-*`): 217 merges on an unadopted candidate (Cascade #5). They are not on `main`; they are
  listed in `result.json` and not composed.
- **No statement, body, attribute, axiom or computability changes**, and nothing is locally identical with a changed
  context.

## Not settled

1. **Four instance names** (all 834 unresolved). Lean named `Combined.Public.instAddNE_combined`, `instMulNE_combined`,
   `instOfNatNE_combined` and `Combined.instDecidableEqGEdge_combined` after the module root, which it does only while
   nothing in the instance's type is declared under that root. Under one root `Cascade` it leaves the suffix off, and the
   plan's namespace rule keeps it, so the plan has no right successor for the four, nor for what is stated with them.
   With the four names in `result.json` (`unresolved.roots`) in the plan's `declarations`, the projection has 13,268 M0,
   18,587 M1 and nothing unresolved. Two corpus instances ending in `_cascadeMemory` lose their suffix the same way.
2. **The enacted body.** Whether it is the projected one can be read only from its compiled facts (`--unified`, below).
3. **Printing.** 51 derived `Repr` instances print a constructor's full name, so `repr` will give `Cascade.Form.…`. The
   engine counts these as M1, the string being σ's image; as a changed evaluation they would be M3.
4. **Names inside strings.** Thirteen declarations write a moved name in a string (`procedure := "Form.Pres.askQ: …"`),
   and no tool edits strings. Unedited, the string names something that is gone. Edited, the body changes, which is M3
   and makes the edition major.
5. **The families waiting on the foundation**: 114, of which 107 lie inside it and 7 include a corpus declaration.
   A stronger corpus result beside an adopted one is minor; in place of the adopted one it is major.
   Another 49 families across the two sides are not consolidated, and 2 are pinned. The ids are in `result.json`;
   `existing(family=…)` gives the members. The seven:

   | family | adopted | corpus |
   |---|---|---|
   | `G-29ec2f9c6b27830f` | `Cascade.Support.shrink_minimal` | `…DeletionFilter.shrink_minimal_unconditional`, without the hypothesis |
   | `E-021f805225de6b8f` | `Cascade.Assembly.Amalg` | `…LocalAmalgamation.LocalAmalg`, the general construction |
   | `O-40c952ca6ca14a35` | `Organization.Redescription.Joint.Section.jointConservative` | `…RelaxedSection.RelSection.jointConservative` |
   | `B-a1c44db7fa3d32bb` | `Form.Pres.eqvGen_invariant` | `…Identifications.eq_of_eqvGen`, more universes |
   | `M-e60bd276ccdf69a8` | `Organization.Incidence.wholesOf` | `…ResponseWarrants.B`, more universes |
   | `D-397fb97be9918b2b` | `Cascade.Examples.Standin.ed` and two copies | `…ExactCap.Examples.ge` |
   | `D-c00edb89da598108` | `Combined.W0`, `Reduce.worldAny` | `…DescriptionWitnesses.Wm` |

   `recoveries.json` classes the candidate's 217 merges. 35 take one theorem into another that stands on `main`: 23 old
   statements follow from the survivor by a recognized adapter and 12 were rejected, 9 of those with a circular adapter
   (the survivor is proved from the theorem it would replace). A rejection does not show inequivalence: four mechanical
   adapters were tried. The other 182 were not tried: 78 survivors exist only on the candidate, and 104 involve a
   definition.

## The version

At least **1.1.0** (minor), from the corpus's additions alone. Items 3, 4 and 5 can each raise it to major. No number is
calculated while anything is unresolved or B is a projection.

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

`run` exits 1 if a check fails or either planted defect (a dropped declaration, a retargeted reference) goes unseen. With
`--unified DUMP_OF_THE_ENACTED_BODY` the same comparison reads the enacted and built body in place of the projection.
Tests: `tests/accounting_test.py`.
