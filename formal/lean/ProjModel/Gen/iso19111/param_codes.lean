-- Written by formal/extract from src/iso19111/param_codes.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.param_codes.PARAM_NAME_CODES {α : Type} [Num α] : (Array (String × Int)) :=
  #[("Co-latitude of cone axis", (1036 : Int)), ("Latitude of natural origin", (8801 : Int)), ("Longitude of natural origin", (8802 : Int)), ("Scale factor at natural origin", (8805 : Int)), ("False easting", (8806 : Int)), ("False northing", (8807 : Int)),
    ("Latitude of projection centre", (8811 : Int)), ("Longitude of projection centre", (8812 : Int)), ("Azimuth at projection centre", (8813 : Int)), ("Angle from Rectified to Skew Grid", (8814 : Int)), ("Scale factor at projection centre", (8815 : Int)), ("Easting at projection centre", (8816 : Int)),
    ("Northing at projection centre", (8817 : Int)), ("Latitude of pseudo standard parallel", (8818 : Int)), ("Scale factor on pseudo standard parallel", (8819 : Int)), ("Latitude of false origin", (8821 : Int)), ("Longitude of false origin", (8822 : Int)), ("Latitude of 1st standard parallel", (8823 : Int)),
    ("Latitude of 2nd standard parallel", (8824 : Int)), ("Easting at false origin", (8826 : Int)), ("Northing at false origin", (8827 : Int)), ("Latitude of standard parallel", (8832 : Int)), ("Longitude of origin", (8833 : Int)), ("Ellipsoid scaling factor", (1038 : Int)),
    ("Projection plane origin height", (1039 : Int)), ("Geocentric X of topocentric origin", (8837 : Int)), ("Geocentric Y of topocentric origin", (8838 : Int)), ("Geocentric Z of topocentric origin", (8839 : Int)), ("Semi-major axis length difference", (8654 : Int)), ("Flattening difference", (8655 : Int)),
    ("Latitude and longitude difference file", (8656 : Int)), ("Geoid (height correction) model file", (8666 : Int)), ("Vertical offset file", (8732 : Int)), ("Geoid model difference file", (1063 : Int)), ("Latitude difference file", (8657 : Int)), ("Longitude difference file", (8658 : Int)),
    ("Unit conversion scalar", (1051 : Int)), ("Latitude offset", (8601 : Int)), ("Longitude offset", (8602 : Int)), ("Vertical Offset", (8603 : Int)), ("Easting offset", (8728 : Int)), ("Northing offset", (8729 : Int)),
    ("Geoid height", (8604 : Int)), ("Geoid undulation", (8604 : Int)), ("A0", (8623 : Int)), ("A1", (8624 : Int)), ("A2", (8625 : Int)), ("B0", (8639 : Int)),
    ("B1", (8640 : Int)), ("B2", (8641 : Int)), ("X-axis translation", (8605 : Int)), ("Y-axis translation", (8606 : Int)), ("Z-axis translation", (8607 : Int)), ("X-axis rotation", (8608 : Int)),
    ("Y-axis rotation", (8609 : Int)), ("Z-axis rotation", (8610 : Int)), ("Scale difference", (8611 : Int)), ("Rate of change of X-axis translation", (1040 : Int)), ("Rate of change of Y-axis translation", (1041 : Int)), ("Rate of change of Z-axis translation", (1042 : Int)),
    ("Rate of change of X-axis rotation", (1043 : Int)), ("Rate of change of Y-axis rotation", (1044 : Int)), ("Rate of change of Z-axis rotation", (1045 : Int)), ("Rate of change of Scale difference", (1046 : Int)), ("Parameter reference epoch", (1047 : Int)), ("Transformation reference epoch", (1049 : Int)),
    ("Ordinate 1 of evaluation point", (8617 : Int)), ("Ordinate 2 of evaluation point", (8618 : Int)), ("Ordinate 3 of evaluation point", (8667 : Int)), ("Bin grid origin I", (8733 : Int)), ("Bin grid origin J", (8734 : Int)), ("Bin grid origin Easting", (8735 : Int)),
    ("Bin grid origin Northing", (8736 : Int)), ("Scale factor of bin grid", (8737 : Int)), ("Bin width on I-axis", (8738 : Int)), ("Bin width on J-axis", (8739 : Int)), ("Map grid bearing of bin grid J-axis", (8740 : Int)), ("Bin node increment on I-axis", (8741 : Int)),
    ("Bin node increment on J-axis", (8742 : Int)), ("Geocentric translation file", (8727 : Int)), ("Inclination in latitude", (8730 : Int)), ("Inclination in longitude", (8731 : Int)), ("EPSG code for Horizontal CRS", (1037 : Int)), ("EPSG code for Interpolation CRS", (1048 : Int)),
    ("Point motion velocity grid file", (1050 : Int)), ("Point motion velocity north grid file", (1072 : Int)), ("Source epoch", (1068 : Int)), ("Target epoch", (1069 : Int)), ("Initial longitude", (8830 : Int)), ("Zone width", (8831 : Int))]

end ProjModel
