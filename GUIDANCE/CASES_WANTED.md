# Cases wanted

This page is for whoever looks for new cases: the [banker's](../.claude/agents/cascade-banker.md) SOURCE and CURATE work. Each entry describes a kind of situation that some part of the mathematics needs to meet and that the collection held rarely or not at all when the page was written (December 2026). It says what the situation must contain and what its record must state. The Lean names show where to read, with `inspect_definition`, which distinctions matter. The case ids are places to start, not examples of the answer.

How to use it:

- Check with `bank_catalogue` and disclosed searches whether the gap is still there. Take an entry out when the cases are in the bank.
- Prefer documented situations. If one has to be constructed, say so in its origin.
- Record what the source says, including what would embarrass a theory. The page does not say what anyone expects, and a case should not either. Where an entry asks for contrasting cases, look equally hard for each.
- Say in the case's origin that it was sought from this page. A case found or written with a declaration in view is not independent evidence for that declaration, and later draws have to be able to see that.
- Do not read this page while examining a sealed claim.

## Withdrawal and correction of reports

**1. Reports that arrive in sequence, some retracted, some sharing a source.** Several reports on one matter come in at known times. At least one is later retracted or superseded, and at least two rest on the same underlying source. The record must give the order of arrival, who relied on whom, and what was concluded at each stage. Start: CB-20261209-1b4bc8, CB-20261210-141153.
*Bears on:* `Cascade.Reports.FaultLedger.future_pcost_eq_iff`, `Cascade.RankedRuns.order_irrelevant_tfae`, `Cascade.Inquiry.Revision.Bitemporal.changed_vs_wrong`.

**2. Several copies of one record, one of them withdrawn.** The same statement is held in more than one place, and the question is about the present state. One copy is withdrawn or found faulty. The record must say which entries are copies, how that is known, and whether the original or only the copy was at fault.
*Bears on:* `Cascade.Support.Additivity.copies_withdraw_reopens`, `Cascade.Support.Additivity.copies_fault_keeps`, `Cascade.RankedRuns.Field.DropCost.copyCost_ne_additive`.

**3. A corrected report that had chosen the next test.** An earlier answer decided which test was run, and that answer is corrected after the test was done. Wanted both with a test that can be repeated and with one that destroyed what it examined. The record must state the rule by which the answer chose the test, the test's reading, and what is still there to be examined.
*Bears on:* `Cascade.Histories.Edits.CorrectionReach.reach_iff`, `Cascade.Inquiry.DisturbingTests.ChosenFromReadings`, `Cascade.Inquiry.DisturbingTests.GroundStep.replay_eq`.

**4. A follow-up question that refers through an earlier answer.** Someone asks about "the valve you named" or "that crack", and the earlier answer that fixed the reference is later changed or withdrawn. The record must quote the follow-up as it was asked and say what the earlier answer rested on.
*Bears on:* `Cascade.Withdrawal.FollowUps.Referent.interch_iff_grounds`, `Cascade.Withdrawal.FollowUps.Referent.yes_after_withdraw_iff`, `Cascade.Histories.Edits.Q2reread_iff`.

**5. The same finding withdrawn with a reason and without one.** Two sibling situations that differ in one respect: a finding is withdrawn because a stated cause made it unreliable, or withdrawn with no cause given. A further sibling in which the finding was never made is useful. The record must keep "withdrawn", "never made" and "denied" apart.
*Bears on:* `Cascade.Histories.Edits.Examples.MissingA1.history_separates`, `Cascade.Histories.Edits.Examples.MissingA1.fixed_input_uniform_iff`, `Cascade.Inquiry.Revision.accounts_of_retraction`.

**6. A stated limit that is retracted or restated.** A finding of the form "at most", "none beyond this point" or "only these" is relied on when a few typical situations are chosen to stand for the rest, and the limit is later changed. Wanted as sibling pairs: the limit resting on one source and on two independent ones, one source withdrawn and both, and a later question about one condition and about several together. The record must say when the typical situations were chosen and which findings do not apply to some region.
*Bears on:* `Cascade.Standin.Representatives.WitnessFamilies.Limits.fresh_survives_withdrawal_iff`, `Cascade.Standin.Representatives.WitnessFamilies.serves_iff_minimal`.

**7. A question with several acceptable responses, each resting on its own premises.** The premises are a short explicit list, any one acceptable response is enough, and a premise used by one response but not by another is withdrawn. The record must list the premises, what each response needed, and what was decided after the withdrawal.
*Bears on:* `Cascade.Withdrawal.resolution_survives_iff_exists_response`, `Cascade.Withdrawal.Survival.single_withdraw_iff`, `Cascade.Withdrawal.Reopening.reopened_iff_essential`.

**8. Two independent investigations and a question of reopening.** One matter was explained twice by people who did not rely on each other. Later a premise of one investigation is challenged and someone asks in so many words whether to reopen. Wanted with one investigation affected and with both. The record must show what the two had in common, if anything.
*Bears on:* `Cascade.Withdrawal.Reopening.stands_or_reopens`, `Cascade.Withdrawal.exclusion_survives_dependents_iff`, `Cascade.Support.Additivity.copies_distinct_established`.

**9. Relief, permission or acceptance that is taken back.** A departure from a requirement was accepted, someone relied on it, and then it was withdrawn or the evidence that it was given was lost. The record must say who had authority to give it, what it covered, the dates of the grant, the reliance and the withdrawal, and what the person relying on it could see.
*Bears on:* `Cascade.Inquiry.Acceptance.owed_after_revocation`, `Cascade.Inquiry.Acceptance.reliance_after_revocation`, `Cascade.Inquiry.Acceptance.record_separates_revocation_iff`.

**10. Reports that become idle, or stop being idle.** A long record in which some report is no longer consulted after later ones arrive, and in which a report is afterwards withdrawn or superseded. The record must date every report and say which were kept, which were discarded and why. Start: CP04-W2-012, CP09-FL-015.
*Bears on:* `Cascade.Inquiry.WarrantedDates.needed`, `Cascade.Inquiry.WarrantedDates.Forgetting.never_needed_iff`, `Cascade.Inquiry.WarrantedDates.exists_removed_or_recovered`.

**11. One part of an inquiry handing a summary to another.** Two teams, shifts or archives work on one matter and only a summary passes between them. Afterwards a report behind the summary is revised, or something the question took for granted turns out false. The record must preserve the summary as passed, and what each side knew that the other did not.
*Bears on:* `Cascade.Withdrawal.Partners.exists_message_iff_profiles`, `Cascade.Withdrawal.Partners.fut_edit_iff`, `Cascade.Language.Presupposition.Evidence.presup_withdraw_iff`.

## Searching and not finding

**12. A search that found nothing, with its coverage stated.** Wanted in three forms: the object could lie across two regions that were searched separately; access depended on conditions at the time; detection needs a minimum contact, size or dose. The record must state where was searched, by what means, what that means would have missed, and whether the object was later found.
*Bears on:* `Cascade.Inspection.Reach.excluded_iff_hits`, `Cascade.Inspection.Reach.silence_settles_iff_dependent`, `Cascade.Observation.Coverage.below_limit_determined`.

**13. An absent report as the only evidence.** Nobody reported, a sensor sent nothing, an alarm is not in the log, and someone draws a conclusion from that. The record must say what would have produced a report, whether that channel was working, and what else is known about it. Start: CP10-S1-011, CP08-F4-018, CP11-PB-001-c1.
*Bears on:* `Cascade.Observation.Coverage.absent_underdetermined`, `Cascade.Observation.Coverage.uncovered_underdetermined`, `Cascade.Inquiry.Schema.Bridge.Rel.allResolve_withSilence_iff`.

**14. A record that contradicts itself far from the question.** Two entries cannot both be true, which is more than two sources giving different values. A question is asked whose answer does not obviously rest on either. The record must quote both entries, say why they cannot be reconciled, and say what the people involved did about the question. Start: CP07-FC-007, CP06-F1-003.
*Bears on:* `Cascade.Support.Separation.outside_relevant_iff`, `Inquiry.Examples.drop_remote_unsound`, `Cascade.Inquiry.Revision.selection_loses_nothing_iff`.

## Regrouping parts, networks and inventories

**15. Parts regrouped for real.** Zones, departments, circuits or drainage areas are merged or split, and direct links between parts are recorded before and after. Wanted: an ordinary merger, one in which the merged parts are not connected to each other, one with flow in one direction only, and one in which the crossings between groups were counted. The record must list the links at both levels rather than infer one level from the other. Start: CP08-PE-001, CP06-V5-009, CP08-PE-002, CP03-C2-003, CP08-E3-006, CP08-E1-005.
*Bears on:* `Cascade.Abstraction.Bridges.AdjUnmediated`, `Cascade.Abstraction.Bridges.coarse_adjUnmediated_iff_entry_exit`, `Cascade.Abstraction.Bridges.admitted_element_mediates`.

**16. Parallel or zoned networks.** Ducts, drainage or escape routes with parallel paths, where a middle part is disconnected or closed. The record must state which paths were open on each occasion and what arrived at the far end, and must not treat a path on the drawing as an open one.
*Bears on:* `Organization.Occurrence.factors_iff`, `Cascade.Organization.Occurrence.JointReach.reach_iff_walk`, `Cascade.Organization.Occurrence.SecondIncidence.row_without_connection`.

**17. A chain of steps, each with its own blockers.** A permit sequence, a set of interlocks, a relay chain or a stratigraphic sequence. Each step can be held up by named things, and each end of the chain can occur without the other. The record must name the blockers of each step and say which were removed, in what order, before the way was open.
*Bears on:* `Cascade.Withdrawal.LayeredPaths.Layered`, `Cascade.Withdrawal.LayeredPaths.blockerChain_avail_iff`, `Cascade.Withdrawal.LayeredPaths.exists_layered_of_monotone`.

**18. An inventory classified in several ways at once.** One list of appliances, rooms or components is sorted by location, by owner, by condition and so on. At least one item known to exist is not on the list, and at least one listed item has a blank in one of the classifications. The record must say which blanks mean "not recorded" and which mean "does not apply".
*Bears on:* `Organization.Perspectives.AllowOrg`, `Cascade.Organization.Perspectives.SupplyReadings.five_statuses`, `Cascade.Organization.CellScope.Listing.completion_stable_iff`.

## How causes and conditions combine

**19. Rival rules for combining two parts.** A verdict on a whole is explained as "both are needed" by one account and "either is enough" by another, for a parallel or series design. The record must state both accounts, the combinations that were observed with their verdicts, the combinations known not to occur and why, and what in the end led people to choose, if anything did.
*Bears on:* `Cascade.Form.Splits.CrossedCuts.three_cases`, `Cascade.Form.Splits.GateProfiles.relative_gate_iff`, `Cascade.Form.Splits.GateProfiles.not_one_bit`.

**20. Two suspected causes seen in a new season or operating mode.** The two causes had always come together. A later season or mode shows one without the other, as when a downspout crack is watched through wet weeks without frost. The record must give the state of both causes and of the effect in each period.
*Bears on:* `Cascade.DutyAssignment.Contribution.not_pivotal_correlated`, `Cascade.DutyAssignment.Contribution.correlated_leaves_intervention_open`, `Cascade.Form.Splits.GateProfiles.and_split_iff`.

**21. An answer that depends on several separate coordinates.** The situations differ in a few independent respects, such as weather, setting and occupant. The answer is known for enough combinations to see which respects matter. Wanted with every combination possible and with some combinations excluded. The record must give the combinations as a table and mark the ones nobody saw.
*Bears on:* `Cascade.Support.Relevance.graft_least`, `Cascade.Support.Relevance.unique_minDet_tfae`, `Cascade.Family.Expansion.Limits.graft_minDet_eq_flip`.

## Shared jobs, duties and roles

**22. A job shared by several parts, over many occasions.** Redundant alarms over many nights, relay logs, parallel suppliers. Each part acts on what it can see, and at least one relies on a stand-in signal for what its partner did. The record must state each part's duty before the events, and give both successes and failures. Documented cases are wanted, because the present ones in the shared-jobs casebook are constructed. If something was changed afterwards, say whether a part was added, a duty rewritten or a new observation supplied.
*Bears on:* `Cascade.DutyAssignment.Services.Division.exact_division`, `Cascade.DutyAssignment.Services.Division.hullClosed_iff`, `Cascade.DutyAssignment.Services.Selection.Adequate`, `Cascade.DutyAssignment.exists_sound_clearing_iff`.

**23. A failure where the record names no part.** The record establishes that there was demand and that the service was not delivered. It gives each part's own conduct on that occasion, or says outright that it is unknown. The record must keep "nobody was at fault" apart from "it is not known who was".
*Bears on:* `Cascade.DutyAssignment.Services.Division.LocatedTo`, `Cascade.DutyAssignment.Services.Division.undetermined_iff_field`, `Cascade.DutyAssignment.Services.Division.exists_minimal_locatedTo_iff`.

**24. Every part's compliance checked, and the whole's result known.** Someone checked each part and each provider against its own duty on one occasion, and the result for the whole is recorded separately, whatever it was. It is best if the same system can also be divided into parts differently. The record must give the duties as they were assigned, not as rewritten after the event.
*Bears on:* `Cascade.Organization.Guarantees.guarantee_iff_compliantFailures_empty`, `Cascade.Organization.Guarantees.compliantFailures_redivision`, `Cascade.Organization.Guarantees.exists_diagnoses_iff_univ`.

**25. The thing in a role is replaced during a known sequence.** A pump, an officer or a sensor is replaced while instructions and reports continue to name the role. Wanted: records that distinguish "repaired" from "replaced", one in which reports about an earlier condition are later corrected, and one in which the replacement happened and nobody updated their belief. The record must date the replacement and quote how each instruction or report referred to its object. Start: CP10-R1-010, CP09-HZ-004.
*Bears on:* `Cascade.Organization.Occupancy.Replacement.repairInstall_future_equiv_iff`, `Cascade.Organization.Occupancy.OperationClasses.fut_rep_rr_iff`, `Cascade.Organization.Occupancy.DatedResolution.exists_constituent_iff_rigid`, `Cascade.Organization.Occupancy.Attribution.place_report_iff`.

## Tests that disturb or destroy

**26. Exact readings from tests that use up what they examine.** Each reading is clear, and each test changes or destroys something another test would have needed. The record must list the tests available at the start, what each one spoils, the order actually followed, and whether the next test was chosen in the light of the last reading or fixed beforehand.
*Bears on:* `Cascade.Inquiry.DisturbingTests.AdaptivePlans.separates_iff_resolves`, `Cascade.Inquiry.DisturbingTests.DestructiveSettling.settles_iff`, `Cascade.Inquiry.DisturbingTests.adaptive_le_joint_of_repeatable`.

**27. A quantity read more closely the more it is disturbed.** Small loads, doses or openings give an estimate, and larger ones give a better one. The question asks for an exact value or for which side of a threshold it lies on. The record must give the size of each disturbance, the error that goes with it, and what limit there was on disturbing further.
*Bears on:* `Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.locallyCertified_iff_isLocallyConstant`, `Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Affine.existsUnique_affine`, `Cascade.Observation.ReadingVerdicts.Accuracy.settledAt_of_accurate`.

**28. A handover after access was lost, or between tests that exclude each other.** The person who takes over can no longer examine the thing, or doing one test ruled out another. Two reports on the same matter, made for different purposes, are especially useful. The record must give the report as handed over, what the receiver could still do, and the question the receiver had to settle.
*Bears on:* `Cascade.Settling.Remedies.ReportSuffices`, `Cascade.Settling.Remedies.exists_reportSuffices_iff`, `Cascade.Settling.Remedies.SettleableD`.

**29. What an act of observation left possible.** For one drain, seal or alarm, the record says what was thought possible before a test, whether the test was run, and what was thought possible afterwards. The record must distinguish ruling out a situation, ruling out a reading, and starting to look at something not looked at before.
*Bears on:* `Cascade.Inspection.HiddenConditions.Drain.test_quiet_settles`, `Cascade.Inquiry.EvidenceRestriction.StableDescent.descent_all_restrictions_iff`, `Cascade.Family.Expansion.Refinement.resolves_pair_iff`.

## Choosing when several answers are acceptable

**30. Three possibilities and the actions acceptable under each.** A guideline, a table of interchangeable parts or an official form lists which actions suit which condition. The condition is one of three, any two of them share an acceptable action, and no action suits all three. Also wanted: four possibilities where any three share an action and all four do not. The record must give the action actually taken, and say whether the list of acceptable actions is written down or only shown by what people accept. Someone not working on the related mathematics should find these.
*Bears on:* `Cascade.Choice.Transversal.Obstruction`, `Cascade.Inquiry.Issues.ObstructionBreaking.KWitnessed`, `Cascade.Settling.settleable_iff_no_obstruction`.

**31. What counts as an answer, fixed before the inquiry began.** A practical inquiry whose acceptable responses are written down in advance, including hedged ones such as "A or B", together with the tests that could be done. The record must quote the question and say whether one acceptable response was enough or all of them had to be established.
*Bears on:* `Cascade.Inquiry.Issues.DisjunctiveAnswers.mem_hedgedIssue_iff`, `Cascade.Inquiry.Issues.MentionAll.mem_mentionAll_iff`, `Cascade.Settling.Obstructions.AccessWitness.witness_bound_iff`.

**32. Choosing step by step while something runs down.** A reserve is spent, or the surroundings respond in ways the chooser does not control, and the chooser must keep an acceptable state going. A second system of the same kind, run differently, makes the best comparison. The record must give the options at each step, the responses, and why the choice was made.
*Bears on:* `Cascade.ChoiceSystem.Simulation.hle`, `Cascade.ChoiceSystem.Simulation.mem_L_of_hle`, `Cascade.ChoiceSystem.Predecessor.V_sub_L`.

**33. No stated end.** Wanted: a first step that fixes a lifetime or test length from an open range; work that always finished although nobody stated a bound; a long record kept through several keepers or instruments; and a choice from an unlimited menu where any two bad outcomes between them rule out every option. The record itself must say that the menu or the duration is unlimited, or that the surroundings and not the chooser decide when it ends. The reader should not have to infer it.
*Bears on:* `Cascade.ChoiceSystem.Predecessor.V_eq_L_iff`, `Cascade.Inquiry.Horizons.AnswerFields.finite_witness_of_loss`, `Cascade.Choice.Transversal.Compactness.exists_finite_sufficient_iff_locallyCertified`.

## Time and return

**34. Parts that reset on their own schedules.** Each part of an assembly comes back to its starting condition at its own times, and someone asks whether the whole is back. Look beyond restarts after a power cut, and beyond houses: relapse, recapture, sites occupied again. One case should have a later revision of which events the parts shared. The record must date each part's return and name the shared events.
*Bears on:* `Cascade.Dynamics.Composition.joint_loop_iff_multiple`, `Cascade.Histories.JointReturns.CommonHistory.HasCommonHistory`, `Cascade.Histories.JointReturns.ManyPartCuts.unavoidable_iff`.

**35. A reading later assigned to another unit.** Two samples were swapped, or a meter reading was filed under the wrong flat, and this is found out after conclusions were drawn. The record must give the readings as first filed and as corrected, and the conclusions drawn from each.
*Bears on:* `Cascade.RankedRuns.TwoReport.readdress_forced_iff`, `Cascade.Histories.Records.swapped_reports_date`, `Cascade.Organization.Occupancy.Misaddressing.sameConstraint_iff`.

**36. A route or remedy that can be used once.** A seal, fuse, escape route or dose serves once and is then spent or changed, and someone later wants it again. The record must say whether it was used, whether it was restored, and what was believed about it at the second attempt.
*Bears on:* `Cascade.Dynamics.Courses.persistence_determined_iff`, `Cascade.Dynamics.Courses.permits_iff`, `Cascade.Dynamics.Courses.coarse_step_hides`.

**37. Overlapping reports of runs, visits or episodes.** Cycling logs, service calls or responses to complaints, kept by more than one observer over partly overlapping times. The question is how many separate runs there were, or whether two reports concern the same one. The record must give each observer's own window and any interruption that was seen.
*Bears on:* `Cascade.Histories.RunGrouping.sameRun_iff`, `Cascade.Histories.RunGrouping.exists_histories_iff`, `Cascade.Histories.RunGrouping.answered_call_field`.

**38. A statement about time that is hard to put in a standard form.** The formal records can say that something occurred, came before, was a different occasion, was covered or read, held at some time or throughout, lasted for a time, left a gap, or happened only between two events. Collect sentences from real records that say something about time and seem to be none of these. The record must give the sentence in its context and the question that turned on it.
*Bears on:* `Cascade.Histories.Records.Sat`, `Cascade.Histories.Time.HoldsWhile`, `Cascade.Histories.Time.scope_undetermined`.

## Counts, amounts and categories

**39. A number that could be one value or another, but not one between.** The open situations allow, say, none or two things of a kind and not one, or one or three and not two, because some of them stand or fall together. The record must say what ties them together and what is known about the total. Start: CP02-S5-002.
*Bears on:* `Cascade.DescriptionCount.Intervals.Realizable.possibleCount_ordConnected_iff`, `Cascade.DescriptionCount.Intervals.mixClosed_iff_graft`, `Cascade.Observation.Coverage.sightings_iff`.

**40. A balance of mass, energy or money that was actually drawn up.** Inputs, outputs and stocks measured over the same intervals by someone with no interest in the claim, with the uncertainty of each. Balances that close and balances that do not are equally wanted. The record must give the figures, not only the conclusion, and say what was done if they did not agree.
*Bears on:* `Cascade.Balance.RecordedDifferences.exists_history_omitting_nothing_iff`, `Cascade.Balance.RecordedDifferences.windowCondition_of_history`, `Cascade.Balance.RecordedDifferences.exists_failure_of_residual_ne_zero`.

**41. Two counts under categories that overlap.** Two published figures describe the same period with categories neither of which contains the other, or a joint state is recorded only coarsely. The record must give both definitions word for word. Start: CP10-L2-007, CP10-S1-009, CP05-P1-019.
*Bears on:* `Cascade.Correspondence.Transfer.PresentationTransport.transport_comp`, `Cascade.Assembly.Order.possible_iff`, `Cascade.Correspondence.Transfer.PresentationTransport.exists_transport_iff`.

## Several accounts, readings and representatives

**42. Three or more partial reports compared in a circle.** Each report covers part of the matter, each neighbouring pair can be compared, and the last can be compared with the first. Include reports each of which is accepted on its own. The record must give each comparison separately, say whether anyone compared all of them together, and say what was done about any disagreement: a report withdrawn, a condition corrected, or a joint state denied.
*Bears on:* `Cascade.Form.Glue.Windows.AcyclicWindows.glue_univ_iff`, `Cascade.Form.Glue.Windows.CyclicConsistency.cycle_realized_on_proper_only`, `Cascade.Form.Glue.Attachment.Examples.CyclicTriangle.minimal_deletion_iff`.

**43. A record and the wholes it could describe.** Two forms. In the first, a different object answers every question the record asks in the same way as the one described. In the second, two descriptions of one thing, neither more precise than the other, are each used to argue that the same record needs correcting. The record must list the questions that were asked.
*Bears on:* `Cascade.Withdrawal.Records.Correction.exists_incomparable_minimal`, `Cascade.Withdrawal.Records.Correction.no_coarsest_retained`, `Cascade.Organization.Correspondence.Wholes.whole_family_not_stable`.

**44. One source open to several readings, alongside one combined record.** A label, clause or log can be read in more than one way, several questions are put to it, and there is also a single record in which the readings were pooled. The record must state each reading in full and say which was used for which question.
*Bears on:* `Cascade.Records.PoolingCertificates.sUnion_pooling_on_iff`, `Cascade.Records.PoolingCertificates.certificate_criterion`, `Cascade.Representatives.pool_not_determines_inter`.

**45. A second question asked of a record kept for the first.** Several accounts of one subject were condensed to answer a declared question, and later a different question is declared. The record must show what was dropped at the first condensation.
*Bears on:* `Cascade.Inquiry.RestrictionFutures.DemandChange.rfut_partIssue_prod_iff`, `Cascade.Inquiry.RestrictionFutures.DemandChange.image_determines_future_iff_injOn`.

**46. Two situations compared before and after new evidence.** The two agree on every question asked so far. Then the same kind of evidence arrives for both, and the answers are compared again. The record must list the questions asked beforehand and keep the object that showed the first answer apart from the answer itself.
*Bears on:* `Cascade.Standin.Representatives.WitnessFamilies.upset_evidence_carries_witness`, `Cascade.Representatives.Limits.serves_restriction_iff`, `Cascade.Representatives.necessity_determined_iff`.

**47. One example standing for a whole class.** A practitioner reasons about all the open situations from one or a few typical ones. Wanted with questions of several kinds: is something possible, is it certain, is it absent, are there at least, at most or exactly so many, and does the question apply at all. Some questions should concern a property the example was not chosen for. The record must say why that example was chosen.
*Bears on:* `Cascade.Representatives.decides_iff_sound_certifiedLe_self`, `Cascade.Bracket.Converse.bottom_exact_iff_hull`, `Cascade.Standin.Representatives.WitnessFamilies.greatest_witness`.

**48. A meaning nobody had used before.** A term or measure is given a sense that no earlier case had, and earlier records are then read with it. The record must quote the first use, and say whether people had taken the earlier records as silent, as undefined, or as already having that sense.
*Bears on:* `Cascade.Answer.Field.CreativeSupply.supply_is_restriction_iff`, `Cascade.Family.Expansion.determined_of_restricting`, `Cascade.Histories.Edits.Examples.MissingA3.supply_is_restriction`.

**49. A closed list of rivals, reached by more than one route.** The rival explanations are complete for a stated reason, the evidence is clear-cut, and the conclusion can be reached in more than one way. A premise of one route is then removed. The record must say why the list is complete.
*Bears on:* `Cascade.Inquiry.RestrictionFutures.Compression.rfut_partIssue_iff_eq_or_resolved`, `Cascade.Withdrawal.Survival.sameFuture_iff_supports`, `Cascade.Inquiry.RestrictionFutures.rfut_iff_words`.

**50. Independent records to read twice.** Ordinary records of the condition of a whole, revised once, or comparing two organisations, chosen without regard to any format. A careful reader's answers are registered first and a formal version is made separately. The record must separate what was reported from what was observed, and what was allowed from what was never supplied, and must keep the subject and time of each statement.
*Bears on:* `Organization.Perspectives.ThreeStatus.a2f2_unsupplied`, `Cascade.Reference.Policies.ifDenotes_iff_strict_or_none`, `Cascade.Organization.Perspectives.SupplyReadings.classification_leaves_reading_open`.

## Tests that need no new case

Two questions can be put to families already disclosed. Neither gives unseen evidence.

- For families whose record leaves the answer open, write down which further information would still matter, before consulting any definition of relevance, and then compare with `Cascade.Support.Relevance.PRelevant`.
- Go through the families that have been used for questions about ruling out rivals, and count how many have a list of rivals that is really complete. That count says how far results about restricting a fixed set of possibilities reach.
