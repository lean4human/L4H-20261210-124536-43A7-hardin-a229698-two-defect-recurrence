-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229698.HardinA229698Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229590.HardinA229590StripData (between)
open D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229698.HardinA229698Strip (a result)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinA229698TailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : hardinA229698Row q k) (rs : List (hardinA229698Row q k)) :
    hardinA229698TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [hardinA229698TailDefects, DefectTransfer.tailDefects,
        hardinA229698BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardinA229698Defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (hardinA229698Row q k)) :
    hardinA229698Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [hardinA229698Defects, DefectTransfer.defects, hardinA229698BondDefects,
        DefectTransfer.bondDefects, hardinA229698TailDefects_eq]

private theorem hardinA229698Count_eq_a (n : ℕ) : hardinA229698Count n = a n := by
  unfold hardinA229698Count a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardinA229698Defects_eq, hardinA229698Between, between,
    hardinA229698Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229698Count_eq_a] using result t
