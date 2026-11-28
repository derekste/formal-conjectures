import EndpointPacking
import EndpointReal
import EightCharacterization

/-! Statement and axiom audit for the endpoint proof of the four-mark conjecture. -/

#check EightPatterns.exceptional_iff_template
#check FourMarkEndpoint.real_endpoint_bound
#check FourMarkProof.endpoint_bound
#check FourMarkProof.endpoint_seven
#check FourMarkProof.EndpointPacking.six_rulers
#check FourMarkProof.EndpointPacking.pack_nine
#check FourMarkProof.EndpointPacking.pack_twelve
#check FourMarkProof.EndpointPacking.four_marks_sharp
#check FourMarkProof.EndpointPacking.disjoint_golomb_rulers_four

#print axioms EightPatterns.exceptional_iff_template
#print axioms FourMarkEndpoint.real_endpoint_bound
#print axioms FourMarkProof.endpoint_bound
#print axioms FourMarkProof.endpoint_seven
#print axioms FourMarkProof.EndpointPacking.six_rulers
#print axioms FourMarkProof.EndpointPacking.pack_nine
#print axioms FourMarkProof.EndpointPacking.pack_twelve
#print axioms FourMarkProof.EndpointPacking.four_marks_sharp
#print axioms FourMarkProof.EndpointPacking.disjoint_golomb_rulers_four
