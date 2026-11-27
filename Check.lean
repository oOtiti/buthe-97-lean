import Buthe97

/-- Check the repaired endpoint using the actual half-weight counting function. -/
example :
    |ButheTail.midpointPrimeCounting 97 - IEANTN.li 97| ≤ ButheTail.printedBand 97 :=
  ButheTail.printed_midpoint_band_small (by norm_num) (by norm_num)

#print axioms ButheTail.printed_midpoint_band_small
#print axioms ButheTail.least_lower_endpoint_through_5000
#print axioms ButheTail.printed_midpoint_band_exception_interval
