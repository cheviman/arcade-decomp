# Name:        reference.cmake
# Description: builds the reference tools of a game on Konami's 68000 boards (MAME's tmnt.cpp family) or on
#              Konami's own CPU (the 053248: The Simpsons) on MAME's cores: kref (the original program on MAME's
#              CPU core against the game's board model) and the oracles of the CPU's disassembler (and of the
#              68000's lift)
# Version:     0.3.2
# Created:     29-10-2026
# Modified:    30-11-2026
# Author:      Sebastian Toyos
#
# The game's CMakeLists.txt includes it when its reference tools are on, after it has made the board's
# runtime and its data library and found Python3::Interpreter, and set:
#   K_CPU                the board's main CPU: 68000 (the default: the tmnt.cpp family) or 053248 (Konami's own
#                        CPU, a 6809 with Konami's opcodes: The Simpsons, Vendetta...)
#   K_GAME_RUNTIME       the board runtime's library (the board model and the ROM set's reader: tmnt_runtime)
#   K_RUNTIME_INCLUDE    the board runtime's headers (default: the game's runtime/include)
# and may set:
#   K_BOARD              the prefix of the board model's names (ssriders: ssriders_read16, "ssriders/machine.h");
#                        unset, TMNT's (kref.cpp's KB macros)
#   K_REFERENCE_VIDEO    OFF for a board whose chips no kvideo draws: kref then runs without the video reference
#                        and without the game's own video (default ON)
#   K_VIDEO_CHIPS        the board's video chips beside the K052109: 051960 (the default: TMNT's K051960/K051937,
#                        video/kvideo.cpp) or 053245 (Sunset Riders' K053244/K053245 and K053251,
#                        video/kvideo_053245.cpp, on the board model's <board>/machine.h)
#   K_GAME_VIDEO         OFF for a game without its own video yet (<board>/video.h): kref draws the reference's
#                        frames (--video-hashes, --video-dump) but has no --video-check, nor --graphics-uses but by
#                        K_GRAPHICS_KEY
#                        (default ON)
#   K_GRAPHICS_KEY       (optional, with K_GAME_VIDEO OFF and K_VIDEO_CHIPS 053245) the work RAM's addresses of the
#                        bytes kref --graphics-uses writes with each use: the reference's chips mark the tiles and
#                        sprite cells they draw (kvideo_053245's kv_uses_start); unset, no --graphics-uses
#   K_REFERENCE_SOUND    OFF for a board whose sound neither ksound (Z80, YM2151, K007232, uPD7759) nor
#                        ksound_053260 (Z80, YM2151, K053260) models: kref then runs without the sound board
#                        (default ON)
#   K_SOUND_CHIPS        the sound board's chips beside the Z80 and the YM2151: 007232 (the default: TMNT's,
#                        sound/ksound.cpp) or 053260 (Sunset Riders', sound/ksound_053260.cpp, on the board model's
#                        <board>/k053260.h, ym2151.h and sound_board.h)
#   K_SOUND_DEFINITIONS  (optional) the sound board's own definitions: K_SOUND_CPU_CLOCK (the Z80's clock when it
#                        is not the chips') and the routes' gains (K_MIX_FM0_LEFT..., K_MIX_PCM)
#   K_GAME_ASSETS        OFF for a game without game/assets.h yet: no --assets check (default ON)
#   K_GAME_FRAME_WAIT    OFF for a board without <board>/frame.h (the address of the program's wait for the
#                        frame): --timing runs the CPU's cycles only (default ON)
#   K_SEVERAL_FRAME_WAITS  ON for a 68000 program that waits for a frame in more places than its main loop: for
#                        --timing frames, <board>_frame_idle_at(ADDRESS) of <board>/frame.h says whether the
#                        instruction there is a wait that finds nothing to do, in place of <BOARD>_FRAME_WAIT and
#                        <board>_frame_idle() (default OFF)
#   K_GAME_DIP           OFF for a board with a test switch (<board>_board.test_switch) instead of DIP switches
#                        (default ON)
#   K_GAME_SOUND         (optional) the game's own sound board's library, for kref --sound-board-check
#                        (with K_GAME_ASSETS OFF it runs on the ROM set's image; with K_SOUND_CPU_CLOCK the
#                        reference's timing model takes the NMI where a block starts: sound/ksound_053260.cpp)
# MAME's sources are MAME 0.289's (mame/, BSD-3-Clause, mame/LICENSE); ymfm's are in ymfm/ (ymfm/LICENSE).

set(K_REFERENCE ${CMAKE_CURRENT_LIST_DIR})
if(NOT DEFINED K_REFERENCE_VIDEO)
	set(K_REFERENCE_VIDEO ON)
endif()
if(NOT DEFINED K_REFERENCE_SOUND)
	set(K_REFERENCE_SOUND ON)
endif()
if(NOT K_RUNTIME_INCLUDE)
	set(K_RUNTIME_INCLUDE ${CMAKE_SOURCE_DIR}/runtime/include)
endif()
if(NOT K_CPU)
	set(K_CPU 68000)
endif()
if(NOT K_SOUND_CHIPS)
	set(K_SOUND_CHIPS 007232)
endif()
if(NOT K_VIDEO_CHIPS)
	set(K_VIDEO_CHIPS 051960)
endif()

# The sound boards' Z80: system32/reference's copy of MAME's core, whose steps are written from z80.lst at build
# time, as MAME does
set(K_Z80 ${K_REFERENCE}/../../system32/reference/mame/z80)
set(K_Z80_STEPS ${CMAKE_BINARY_DIR}/generated/cpu/z80/z80.hxx)
add_custom_command(OUTPUT ${K_Z80_STEPS}
	COMMAND ${CMAKE_COMMAND} -E make_directory ${CMAKE_BINARY_DIR}/generated/cpu/z80
	COMMAND Python3::Interpreter ${K_Z80}/z80make.py z80 ${K_Z80}/z80.lst ${K_Z80_STEPS}
	DEPENDS ${K_Z80}/z80make.py ${K_Z80}/z80.lst
	VERBATIM)
# Konami's CPU (the 052001 and the 053248): MAME's 6809 core with Konami's opcodes, whose steps are written from
# m6809.lst and konami.lst at build time, as MAME's own build does (m6809make.py), on stub6809/emu.h; and its
# disassembler, the one the CPU's frontend is compared with (oracle_konami)
if(K_CPU STREQUAL "053248")
	set(K_M6809 ${K_REFERENCE}/mame/m6809)
	set(K_M6809_GENERATED ${CMAKE_BINARY_DIR}/generated/cpu/m6809)
	set(K_M6809_OUTPUTS "")
	foreach(K_LIST m6809 konami)
		add_custom_command(OUTPUT ${K_M6809_GENERATED}/${K_LIST}.hxx
			COMMAND ${CMAKE_COMMAND} -E make_directory ${K_M6809_GENERATED}
			COMMAND ${CMAKE_COMMAND} -DPYTHON=${Python3_EXECUTABLE} -DSCRIPT=${K_M6809}/m6809make.py
				-DINPUT=${K_M6809}/${K_LIST}.lst -DOUTPUT=${K_M6809_GENERATED}/${K_LIST}.hxx
				-P ${K_REFERENCE}/run_to_file.cmake
			DEPENDS ${K_M6809}/m6809make.py ${K_M6809}/${K_LIST}.lst ${K_M6809}/base6x09.lst
			VERBATIM)
		list(APPEND K_M6809_OUTPUTS ${K_M6809_GENERATED}/${K_LIST}.hxx)
	endforeach()
	add_library(konami_cpu_reference STATIC
		${K_M6809}/m6809.cpp
		${K_M6809}/konami.cpp
		${K_M6809}/6x09dasm.cpp
		${K_M6809_OUTPUTS}
	)
	target_include_directories(konami_cpu_reference PUBLIC ${K_REFERENCE}/stub6809 ${K_M6809}
		PRIVATE ${CMAKE_BINARY_DIR}/generated)
	target_compile_features(konami_cpu_reference PUBLIC cxx_std_20)
	if(MSVC)
		target_compile_options(konami_cpu_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127)
	endif()

	add_executable(oracle_konami ${K_REFERENCE}/oracle_konami.cpp)
	target_link_libraries(oracle_konami PRIVATE konami_cpu_reference)

	# The lift's oracle: one instruction at a time on the core, from given states (compare_konami_lift_with_mame.py)
	add_executable(oracle_konami_step ${K_REFERENCE}/oracle_konami_step.cpp)
	target_link_libraries(oracle_konami_step PRIVATE konami_cpu_reference)

	# The sound board: MAME's Z80 and K053260, ymfm's YM2151 (sound/ksound_053260.cpp)
	add_library(ksound_053260_reference STATIC
		${K_REFERENCE}/sound/ksound_053260.cpp
		${K_REFERENCE}/ymfm/ymfm_opm.cpp
		${K_Z80_STEPS}
	)
	target_include_directories(ksound_053260_reference
		PUBLIC ${K_REFERENCE}/sound
		PRIVATE ${K_RUNTIME_INCLUDE} ${K_REFERENCE}/ymfm ${K_Z80} ${K_REFERENCE}/mame/sound
			${CMAKE_BINARY_DIR}/generated)
	target_compile_features(ksound_053260_reference PUBLIC cxx_std_20)
	if(MSVC)
		target_compile_options(ksound_053260_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127 /wd4018)
	endif()

	# MAME's K052109, K053246/K053247 and K053251 drawing the board model's frames (video/kvideo_053246.cpp)
	add_library(kvideo_053246_reference STATIC ${K_REFERENCE}/video/kvideo_053246.cpp)
	target_include_directories(kvideo_053246_reference
		PUBLIC ${K_REFERENCE}/video
		PRIVATE ${K_RUNTIME_INCLUDE} ${K_REFERENCE}/mame/emu ${K_REFERENCE}/mame/util ${K_REFERENCE}/mame/konami)
	target_compile_features(kvideo_053246_reference PUBLIC cxx_std_20)
	if(MSVC)
		target_compile_options(kvideo_053246_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127 /wd4018)
	endif()

	# kref: the original program on MAME's core against the game's board model (its runtime's simpsons/machine.h)
	# (the CPU's library first: its emu.h is the one kref takes)
	add_executable(kref ${K_REFERENCE}/kref_053248.cpp)
	target_include_directories(kref PRIVATE ${K_RUNTIME_INCLUDE})
	target_link_libraries(kref PRIVATE konami_cpu_reference ksound_053260_reference kvideo_053246_reference
		${K_GAME_RUNTIME})
	# the game's own sound board, when it has one (K_GAME_SOUND: the decompiled sound program on the board's own
	# chips), which kref --sound-board-check runs beside MAME's
	if(K_GAME_SOUND)
		target_link_libraries(kref PRIVATE ${K_GAME_SOUND})
		target_compile_definitions(kref PRIVATE K_GAME_SOUND_BOARD=1)
	endif()
	if(MSVC)
		target_compile_options(kref PRIVATE /wd4244 /wd4267)
	endif()
	return()    # the rest is the 68000 boards'
endif()

# MAME's 68000 core: its handlers are written from m68000.lst at build time, as MAME's own build does
# (m68000gen.py); the direct ones only (m68000_spaces.cpp)
set(K_M68000 ${K_REFERENCE}/mame/m68000)
set(K_M68000_GENERATED ${CMAKE_BINARY_DIR}/generated/cpu/m68000)
set(K_M68000_OUTPUTS "")
foreach(K_PART header:m68000-head.h decode:m68000-decode.cpp sdf:m68000-sdf.cpp sdp:m68000-sdp.cpp)
	string(REPLACE ":" ";" K_PART "${K_PART}")
	list(GET K_PART 0 K_MODE)
	list(GET K_PART 1 K_FILE)
	add_custom_command(OUTPUT ${K_M68000_GENERATED}/${K_FILE}
		COMMAND ${CMAKE_COMMAND} -E make_directory ${K_M68000_GENERATED}
		COMMAND Python3::Interpreter ${K_M68000}/m68000gen.py ${K_MODE} ${K_M68000}/m68000.lst
			${K_M68000_GENERATED}/${K_FILE}
		DEPENDS ${K_M68000}/m68000gen.py ${K_M68000}/m68000.lst
		VERBATIM)
	list(APPEND K_M68000_OUTPUTS ${K_M68000_GENERATED}/${K_FILE})
endforeach()
add_library(m68000_reference STATIC
	${K_M68000}/m68000.cpp
	${K_M68000}/m68kdasm.cpp
	${K_REFERENCE}/m68000_spaces.cpp
	${K_M68000_OUTPUTS}
)
target_include_directories(m68000_reference PUBLIC ${K_REFERENCE}/stub ${K_M68000} ${K_M68000_GENERATED})
target_compile_features(m68000_reference PUBLIC cxx_std_20)
if(MSVC)
	target_compile_options(m68000_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127)
endif()

# MAME's 68000 disassembler, the one the 68000 frontend (m68000/) is compared with
add_executable(oracle_m68k ${K_REFERENCE}/oracle_m68k.cpp)
target_link_libraries(oracle_m68k PRIVATE m68000_reference)

# MAME's 68000 core running one instruction at a time from given states, the one the 68000's lift
# (m68000/lift.py) is compared with (compare_lift_with_mame.py)
add_executable(oracle_m68k_step ${K_REFERENCE}/oracle_m68k_step.cpp)
target_link_libraries(oracle_m68k_step PRIVATE m68000_reference)

# The C the translator writes for the program's instructions, on the game runtime's m68000/ops.h, run from the
# same states (compare_lift_with_mame.py --c writes build/lift_check/cases.c from the user's ROM)
file(GLOB K_LIFT_CASES CONFIGURE_DEPENDS ${CMAKE_SOURCE_DIR}/build/lift_check/cases.c)
if(K_LIFT_CASES)
	add_executable(lift_check_m68k ${K_REFERENCE}/lift_check_m68k.c ${K_LIFT_CASES})
	target_include_directories(lift_check_m68k PRIVATE ${K_RUNTIME_INCLUDE})
	if(MSVC)
		target_compile_options(lift_check_m68k PRIVATE /bigobj)
	endif()
endif()

set(K_KREF_LIBRARIES m68000_reference)
set(K_KREF_DEFINITIONS "")
foreach(K_PART ASSETS FRAME_WAIT DIP)
	if(DEFINED K_GAME_${K_PART} AND NOT K_GAME_${K_PART})
		list(APPEND K_KREF_DEFINITIONS K_NO_${K_PART})
	endif()
endforeach()
if(K_SEVERAL_FRAME_WAITS)
	list(APPEND K_KREF_DEFINITIONS K_SEVERAL_FRAME_WAITS)
endif()
if(K_BOARD)
	string(TOUPPER ${K_BOARD} K_BOARD_UPPER)
	list(APPEND K_KREF_DEFINITIONS K_BOARD=${K_BOARD} K_BOARD_UPPER=${K_BOARD_UPPER})
endif()

if(K_REFERENCE_VIDEO)
if(DEFINED K_GAME_VIDEO AND NOT K_GAME_VIDEO)
	list(APPEND K_KREF_DEFINITIONS K_NO_GAME_VIDEO)
endif()
if(K_VIDEO_CHIPS STREQUAL "053245")
# MAME's K052109, K053244/K053245 and K053251 drawing the board model's frames (video/kvideo_053245.cpp)
add_library(kvideo_reference STATIC ${K_REFERENCE}/video/kvideo_053245.cpp)
list(APPEND K_KREF_DEFINITIONS K_VIDEO_053245)
if(K_GRAPHICS_KEY AND DEFINED K_GAME_VIDEO AND NOT K_GAME_VIDEO)
	string(REPLACE ";" "," K_GRAPHICS_KEY_LIST "${K_GRAPHICS_KEY}")
	list(APPEND K_KREF_DEFINITIONS K_REFERENCE_USES "K_GRAPHICS_KEY=${K_GRAPHICS_KEY_LIST}")
endif()
else()
# MAME's K052109 and K051960 drawing the board model's frames: the frames the game's video has to match
add_library(kvideo_reference STATIC ${K_REFERENCE}/video/kvideo.cpp)
endif()
target_include_directories(kvideo_reference
	PUBLIC ${K_REFERENCE}/video
	PRIVATE ${K_RUNTIME_INCLUDE} ${K_REFERENCE}/mame/emu ${K_REFERENCE}/mame/util ${K_REFERENCE}/mame/konami)
target_compile_features(kvideo_reference PUBLIC cxx_std_20)
if(MSVC)
	target_compile_options(kvideo_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127 /wd4018)
endif()
list(APPEND K_KREF_LIBRARIES kvideo_reference)
else()
list(APPEND K_KREF_DEFINITIONS K_NO_VIDEO)
endif()

if(K_REFERENCE_SOUND)
if(K_SOUND_CHIPS STREQUAL "053260")
# The sound board: MAME's Z80 and K053260, ymfm's YM2151 (sound/ksound_053260.cpp), on the board model's names
add_library(ksound_reference STATIC
	${K_REFERENCE}/sound/ksound_053260.cpp
	${K_REFERENCE}/ymfm/ymfm_opm.cpp
	${K_Z80_STEPS}
)
if(K_BOARD)
	target_compile_definitions(ksound_reference PRIVATE K_BOARD=${K_BOARD} K_BOARD_UPPER=${K_BOARD_UPPER})
endif()
list(APPEND K_KREF_DEFINITIONS K_SOUND_053260)
else()
# The sound board: MAME's Z80 (system32/reference's copy of the core), K007232 and uPD7759, ymfm's YM2151
add_library(ksound_reference STATIC
	${K_REFERENCE}/sound/ksound.cpp
	${K_REFERENCE}/ymfm/ymfm_opm.cpp
	${K_Z80_STEPS}
)
endif()
target_compile_definitions(ksound_reference PRIVATE ${K_SOUND_DEFINITIONS})
target_include_directories(ksound_reference
	PUBLIC ${K_REFERENCE}/sound
	PRIVATE ${K_RUNTIME_INCLUDE} ${K_REFERENCE}/ymfm ${K_Z80} ${K_REFERENCE}/mame/sound
		${CMAKE_BINARY_DIR}/generated)
target_compile_features(ksound_reference PUBLIC cxx_std_20)
if(MSVC)
	target_compile_options(ksound_reference PRIVATE /bigobj /wd4244 /wd4267 /wd4100 /wd4146 /wd4127 /wd4018)
endif()
list(APPEND K_KREF_LIBRARIES ksound_reference)
else()
list(APPEND K_KREF_DEFINITIONS K_NO_SOUND)
endif()

add_executable(kref ${K_REFERENCE}/kref.cpp)
target_include_directories(kref PRIVATE ${K_RUNTIME_INCLUDE})
target_compile_definitions(kref PRIVATE ${K_KREF_DEFINITIONS})
target_link_libraries(kref PRIVATE ${K_KREF_LIBRARIES} ${K_GAME_RUNTIME})
# the game's own sound board, when it has one (K_GAME_SOUND: the decompiled sound program on the board's own
# chips), which kref --sound-board-check runs beside MAME's
if(K_GAME_SOUND)
	target_link_libraries(kref PRIVATE ${K_GAME_SOUND})
	target_compile_definitions(kref PRIVATE K_GAME_SOUND_BOARD=1)
endif()
