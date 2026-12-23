# Name:        reference.cmake
# Description: builds yref, the reference of a game on Sega's Y-Board: the original programs on MAME's cores
#              (three 68000s, the Z80, the sprites and the rotation, the YM2151 and the 315-5218)
# Version:     0.1.0
# Created:     22-12-2026
# Modified:    22-12-2026
# Author:      Sebastian Toyos
#
# The game's CMakeLists.txt includes it when its reference tools are on, after it has found
# Python3::Interpreter, and sets:
#   Y_GAME_RUNTIME       the library with the ROM set's reader, its regions (game/extract.h, game/data.h) and the
#                        control scripts (yboard/inputs.h, yboard/script.h), whose headers it carries
#
# MAME's sources are MAME 0.289's (mame/, BSD-3-Clause, mame/LICENSE). The 68000, ymfm and the stand-ins they share
# are konami/reference's, the Z80 system32/reference's.

set(Y_REFERENCE ${CMAKE_CURRENT_LIST_DIR})
set(Y_KONAMI ${Y_REFERENCE}/../../konami/reference)
set(Y_Z80 ${Y_REFERENCE}/../../system32/reference/mame/z80)
set(Y_GENERATED ${CMAKE_BINARY_DIR}/generated)
set(Y_WARNINGS "")
if(MSVC)
	set(Y_WARNINGS /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127 /wd4018)
endif()

# MAME's cores are written from their lists at build time, as MAME's own build does
set(Y_Z80_STEPS ${Y_GENERATED}/cpu/z80/z80.hxx)
add_custom_command(OUTPUT ${Y_Z80_STEPS}
	COMMAND ${CMAKE_COMMAND} -E make_directory ${Y_GENERATED}/cpu/z80
	COMMAND Python3::Interpreter ${Y_Z80}/z80make.py z80 ${Y_Z80}/z80.lst ${Y_Z80_STEPS}
	DEPENDS ${Y_Z80}/z80make.py ${Y_Z80}/z80.lst
	VERBATIM)
set(Y_M68000 ${Y_KONAMI}/mame/m68000)
set(Y_M68000_OUTPUTS "")
foreach(Y_PART header:m68000-head.h decode:m68000-decode.cpp sdf:m68000-sdf.cpp sdp:m68000-sdp.cpp)
	string(REPLACE ":" ";" Y_PART "${Y_PART}")
	list(GET Y_PART 0 Y_MODE)
	list(GET Y_PART 1 Y_FILE)
	add_custom_command(OUTPUT ${Y_GENERATED}/cpu/m68000/${Y_FILE}
		COMMAND ${CMAKE_COMMAND} -E make_directory ${Y_GENERATED}/cpu/m68000
		COMMAND Python3::Interpreter ${Y_M68000}/m68000gen.py ${Y_MODE} ${Y_M68000}/m68000.lst
			${Y_GENERATED}/cpu/m68000/${Y_FILE}
		DEPENDS ${Y_M68000}/m68000gen.py ${Y_M68000}/m68000.lst
		VERBATIM)
	list(APPEND Y_M68000_OUTPUTS ${Y_GENERATED}/cpu/m68000/${Y_FILE})
endforeach()
add_library(m68000_reference STATIC ${Y_M68000}/m68000.cpp ${Y_M68000}/m68kdasm.cpp ${Y_KONAMI}/m68000_spaces.cpp
	${Y_M68000_OUTPUTS})
target_include_directories(m68000_reference PUBLIC ${Y_KONAMI}/stub ${Y_M68000} ${Y_GENERATED}/cpu/m68000)
target_compile_features(m68000_reference PUBLIC cxx_std_20)
target_compile_options(m68000_reference PRIVATE ${Y_WARNINGS})

add_library(yio_reference STATIC ${Y_REFERENCE}/io/yio.cpp)
target_include_directories(yio_reference PRIVATE ${Y_REFERENCE}/io)

add_library(yvideo_reference STATIC ${Y_REFERENCE}/video/yvideo.cpp)
target_include_directories(yvideo_reference PRIVATE ${Y_REFERENCE}/video ${Y_REFERENCE} ${Y_REFERENCE}/mame
	${Y_KONAMI}/video ${Y_KONAMI}/mame/emu ${Y_KONAMI}/mame/util)

add_library(ysound_reference STATIC ${Y_REFERENCE}/sound/ysound.cpp ${Y_KONAMI}/ymfm/ymfm_opm.cpp ${Y_Z80_STEPS})
target_include_directories(ysound_reference PRIVATE ${Y_REFERENCE}/sound ${Y_KONAMI}/sound ${Y_KONAMI}/ymfm ${Y_Z80}
	${Y_GENERATED})

foreach(Y_LIBRARY yio_reference yvideo_reference ysound_reference)
	target_compile_features(${Y_LIBRARY} PUBLIC cxx_std_20)
	target_compile_options(${Y_LIBRARY} PRIVATE ${Y_WARNINGS})
	target_link_libraries(${Y_LIBRARY} PRIVATE ${Y_GAME_RUNTIME})
endforeach()

add_executable(yref ${Y_REFERENCE}/yref.cpp)
target_include_directories(yref PRIVATE ${Y_REFERENCE})
target_link_libraries(yref PRIVATE m68000_reference yio_reference yvideo_reference ysound_reference ${Y_GAME_RUNTIME})
target_compile_options(yref PRIVATE ${Y_WARNINGS})
