# Name:        assets.cmake
# Description: the shared assets pack's libraries (apack.h): arcade_assets, which a game's runtime links, and
#              arcade_assets_tool, which its check alone links (apack_tool.h)
# Version:     0.1.0
# Created:     10-12-2026
# Modified:    10-12-2026
# Author:      Sebastian Toyos
#
#    license:BSD-3-Clause
# A game's CMakeLists.txt includes it: include(${CMAKE_SOURCE_DIR}/tools/core/runtime/assets/assets.cmake). The
# sources are plain C11 that includes nothing of a game's, so one library serves all of a game's builds.

set(ARCADE_ASSETS ${CMAKE_CURRENT_LIST_DIR})

add_library(arcade_assets STATIC ${ARCADE_ASSETS}/apack.c)
target_include_directories(arcade_assets PUBLIC ${ARCADE_ASSETS})

add_library(arcade_assets_tool STATIC EXCLUDE_FROM_ALL ${ARCADE_ASSETS}/apack_tool.c)
target_link_libraries(arcade_assets_tool PUBLIC arcade_assets)
