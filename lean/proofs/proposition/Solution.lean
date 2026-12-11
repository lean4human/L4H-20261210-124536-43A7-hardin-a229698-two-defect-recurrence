-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229698.HardinA229698Strip

private theorem hardinA229698_count_eq (n : ℕ) :
    hardinA229698Count n = D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229698.HardinA229698Strip.a n := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardinA229698_count_eq] using D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229698.HardinA229698Strip.result t
